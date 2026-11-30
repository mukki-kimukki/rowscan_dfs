use rowscan_dfs::{solve_query, solve_race_query, solve_with, Options, Puzzle, SolutionQuery};
use std::process::Command;

// Independent oracle: grow each pair's simple path from its first clue to its
// mate. Other clues and previously used vertices are obstacles. Blanks left
// over after the last pair need no further decisions.
fn raw_solutions(p: &Puzzle) -> Vec<Vec<u8>> {
    struct Paths<'a> {
        p: &'a Puzzle,
        starts: Vec<usize>,
        links: Vec<u8>,
        answers: Vec<Vec<u8>>,
    }
    impl Paths<'_> {
        fn walk(&mut self, pair: usize, c: usize) {
            let w = self.p.width;
            let neighbors = [
                c.checked_sub(w),
                (c % w + 1 < w).then_some(c + 1),
                (c + w < self.links.len()).then_some(c + w),
                (!c.is_multiple_of(w)).then(|| c - 1),
            ];
            for (d, n) in neighbors.into_iter().enumerate() {
                let Some(n) = n else { continue };
                let clue = self.p.cells[n];
                if self.links[n] != 0 || (clue != 0 && clue as usize != pair + 1) {
                    continue;
                }
                let edge = 1 << d;
                self.links[c] |= edge;
                self.links[n] = 1 << ((d + 2) % 4);
                if clue == 0 {
                    self.walk(pair, n);
                } else if pair + 1 == self.starts.len() {
                    self.answers.push(self.links.clone());
                } else {
                    self.walk(pair + 1, self.starts[pair + 1]);
                }
                self.links[n] = 0;
                self.links[c] ^= edge;
            }
        }
    }
    let starts = (1..=p.pairs)
        .map(|pair| p.cells.iter().position(|&v| v as usize == pair).unwrap())
        .collect();
    let mut paths = Paths {
        p,
        starts,
        links: vec![0; p.cells.len()],
        answers: Vec::new(),
    };
    paths.walk(0, paths.starts[0]);
    paths.answers
}

struct Rng(u64);
impl Rng {
    fn below(&mut self, n: usize) -> usize {
        self.0 = self
            .0
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        ((self.0 >> 32) as usize) % n
    }
}

fn small_board(rng: &mut Rng, i: usize) -> Puzzle {
    let width = 4 + i % 3;
    let height = 4 + (i / 3) % 3;
    let area = width * height;
    // Bound the number of free vertices so even exhaustive 6x6 tests stay small.
    let pairs = (area - 12) / 3 + rng.below(3);
    let mut cells = vec![0; area];
    let mut order: Vec<_> = (0..area).collect();
    if i.is_multiple_of(2) {
        for j in (1..area).rev() {
            order.swap(j, rng.below(j + 1));
        }
        for (j, &c) in order[..2 * pairs].iter().enumerate() {
            cells[c] = (j / 2 + 1) as u16;
        }
    } else {
        // Random endpoints on disjoint intervals of a snake give solvable
        // boards as well as the unconstrained random clue placements above.
        for (y, row) in order.chunks_mut(width).enumerate() {
            if y % 2 != 0 {
                row.reverse();
            }
        }
        if rng.below(2) == 0 {
            order.reverse();
        }
        for j in 0..pairs {
            let block = &order[j * area / pairs..(j + 1) * area / pairs];
            let a = rng.below(block.len() - 1);
            let b = a + 1 + rng.below(block.len() - 1 - a);
            cells[block[a]] = (j + 1) as u16;
            cells[block[b]] = (j + 1) as u16;
        }
    }
    Puzzle {
        width,
        height,
        pairs,
        cells,
    }
}

fn matches_query(p: &Puzzle, links: &[u8], q: &SolutionQuery) -> bool {
    let used = q
        .require_used
        .iter()
        .all(|&(x, y)| links[y * p.width + x] != 0);
    used && q.forbid_edges.iter().all(|&(a, b)| {
        let bit = if a.1 == b.1 { 2 } else { 4 };
        let a = a.1 * p.width + a.0;
        let b = b.1 * p.width + b.0;
        let from = a.min(b);
        links[from] & bit == 0
    })
}

#[test]
fn randomized_queries_against_exhaustive_paths() {
    let mut rng = Rng(147);
    let mut positives = [0; 3];
    let mut negatives = [0; 3];
    let mut raw_siblings = 0;
    let mut canonical_siblings = 0;
    for i in 0..144 {
        let p = small_board(&mut rng, i);
        let all = raw_solutions(&p);
        let direction = (i % 8) as u8;
        let options = Options {
            cut: [0, 1, 5][i % 3],
            memo_bits: if i % 3 == 0 { 0 } else { 7 },
            diag_shortcut: i % 4 >= 2,
            ..Options::none()
        };
        let canonical = solve_with(&p, direction, &options);
        assert_eq!(canonical.solutions > 0, !all.is_empty(), "board {i}");
        // Raw siblings can collapse to one canonical answer. Check the cap
        // against independent raw membership and the fixed orientation's count.
        for cap in [1, 2, 3] {
            let q = SolutionQuery {
                max_solutions: Some(cap),
                ..SolutionQuery::default()
            };
            let out = solve_query(&p, direction, &options, &q).unwrap();
            assert_eq!(
                out.solutions,
                canonical.solutions.min(cap),
                "board {i}, cap {cap}"
            );
            assert_eq!(out.complete, canonical.solutions < cap);
            if let Some(first) = out.first_solution {
                assert!(all.contains(&first));
            }
        }
        if let Some(known) = all.first() {
            let q = SolutionQuery {
                known_solution: Some(known.clone()),
                ..SolutionQuery::default()
            };
            let out = solve_query(&p, direction, &options, &q).unwrap();
            let expected =
                canonical.solutions > 1 || canonical.first_solution.as_ref() != Some(known);
            assert_eq!(out.different_solution.is_some(), expected, "board {i}");
            assert_eq!(out.complete, !expected);
            if let Some(witness) = out.different_solution {
                assert_ne!(&witness, known);
                assert!(all.contains(&witness));
            }
            canonical_siblings += usize::from(canonical.solutions > 1);
            // Requiring a clue is tautological under the raw rules. This also
            // checks differing-witness existence directly against every raw path.
            let c = p.cells.iter().position(|&v| v != 0).unwrap();
            let q = SolutionQuery {
                require_used: vec![(c % p.width, c / p.width)],
                ..q
            };
            let out = solve_query(&p, direction, &options, &q).unwrap();
            let different = all.iter().any(|s| s != known);
            assert_eq!(out.different_solution.is_some(), different, "raw board {i}");
            if let Some(witness) = out.different_solution {
                assert_ne!(&witness, known);
                assert!(all.contains(&witness));
            }
            raw_siblings += usize::from(different);
            for cap in [2, 3] {
                let limited = SolutionQuery {
                    known_solution: None,
                    max_solutions: Some(cap),
                    ..q.clone()
                };
                let out = solve_query(&p, direction, &options, &limited).unwrap();
                let nth_exists = all.get(cap as usize - 1).is_some();
                assert_eq!(!out.complete, nth_exists, "raw board {i}, cap {cap}");
                assert_eq!(out.solutions == cap, nth_exists);
            }
        }
        let cell = |rng: &mut Rng| (rng.below(p.width), rng.below(p.height));
        let mut edge = || {
            let (x, y) = cell(&mut rng);
            if rng.below(2) == 0 {
                ((x, y), (if x == 0 { 1 } else { x - 1 }, y))
            } else {
                ((x, y), (x, if y == 0 { 1 } else { y - 1 }))
            }
        };
        let edges = vec![edge(), edge()];
        let used = vec![cell(&mut rng), cell(&mut rng)];
        for kind in 0..3 {
            let q = SolutionQuery {
                forbid_edges: if kind == 1 { vec![] } else { edges.clone() },
                require_used: if kind == 0 { vec![] } else { used.clone() },
                max_solutions: Some(1),
                ..SolutionQuery::default()
            };
            let exists = all.iter().any(|s| matches_query(&p, s, &q));
            for d in 0..8 {
                let out = solve_query(&p, d, &options, &q).unwrap();
                assert_eq!(
                    out.solutions != 0,
                    exists,
                    "board {i} d{d}, {q:?}\n{}",
                    p.to_text()
                );
                assert_eq!(out.complete, !exists);
                assert_eq!(out.memo_slots, 0);
                if let Some(links) = out.first_solution {
                    assert!(all.contains(&links) && matches_query(&p, &links, &q));
                }
            }
            positives[kind] += usize::from(exists);
            negatives[kind] += usize::from(!exists);
        }
    }
    assert!(raw_siblings > 10 && canonical_siblings > 0);
    assert!(positives.iter().chain(&negatives).all(|&n| n > 10));
}

#[test]
fn root_caps_and_noncanonical_detours_in_all_orientations() {
    let p = Puzzle::parse("--\n11\n..\n--").unwrap();
    let direct = vec![2, 8, 0, 0];
    let detour = vec![4, 4, 3, 9];
    let all = raw_solutions(&p);
    assert!(all.contains(&detour) && all.contains(&direct));
    for d in 0..8 {
        for threads in [1, 2] {
            let options = Options {
                threads,
                cut: 1,
                diag_shortcut: true,
                memo_bits: 5,
                ..Options::none()
            };
            let mut q = SolutionQuery {
                known_solution: Some(direct.clone()),
                ..SolutionQuery::default()
            };
            let same = solve_query(&p, d, &options, &q).unwrap();
            assert!(same.complete && same.different_solution.is_none());
            q.max_solutions = Some(1);
            let capped = solve_query(&p, d, &options, &q).unwrap();
            assert_eq!(capped.solutions, 1);
            assert_eq!(capped.steps, 0);
            assert!(!capped.complete && capped.different_solution.is_none());
            q.known_solution = Some(detour.clone());
            let sibling = solve_query(&p, d, &options, &q).unwrap();
            assert_eq!(sibling.different_solution.as_ref(), Some(&direct));
            q.known_solution = Some(direct.clone());
            q.require_used = vec![(0, 1), (0, 0), (0, 1)];
            q.forbid_edges = vec![((1, 0), (0, 0)), ((0, 0), (1, 0))];
            let alt = solve_query(&p, d, &options, &q).unwrap();
            assert_eq!(alt.different_solution.as_ref(), Some(&detour));
            q.forbid_edges.push(((1, 0), (1, 1)));
            let none = solve_query(&p, d, &options, &q).unwrap();
            assert!(none.complete && none.different_solution.is_none() && none.solutions == 0);
        }
    }
}

#[test]
fn race_probes_and_workers_share_the_winners_remaining_limit() {
    let p = Puzzle::parse(include_str!("fixtures/end_check_across_interior.txt")).unwrap();
    let all = raw_solutions(&p);
    for threads in [1, 2, 4] {
        let opts = Options {
            threads,
            memo_bits: 7,
            cut: 1,
            race_candidates: 1,
            ..Options::none()
        };
        let d = p.directions_by_width()[0];
        let baseline = solve_with(&p, d, &Options { threads: 1, ..opts });
        assert_eq!(baseline.solutions, 3);
        for budget in [1, 2, 3, 5, 10] {
            for cap in [1, 2, 3, 4] {
                let q = SolutionQuery {
                    max_solutions: Some(cap),
                    ..SolutionQuery::default()
                };
                let race = solve_race_query(&p, budget, &opts, &q).unwrap();
                assert_eq!(race.outcome.solutions, cap.min(3));
                assert_eq!(race.outcome.complete, cap > 3);
                assert!(all.contains(race.outcome.first_solution.as_ref().unwrap()));
                if budget == 3 && cap >= 2 {
                    // The probe has accepted the first answer at step 2.
                    // Its count and masks must survive serial and parallel resume.
                    assert!(!race.candidates[0].finished);
                    assert_eq!(race.outcome.first_solution, baseline.first_solution);
                }
            }
            let q = SolutionQuery {
                known_solution: baseline.first_solution.clone(),
                ..SolutionQuery::default()
            };
            let race = solve_race_query(&p, budget, &opts, &q).unwrap();
            let witness = race.outcome.different_solution.unwrap();
            assert!(all.contains(&witness) && Some(witness) != q.known_solution);
        }
    }
    // Distinct raw paths create many simultaneous opportunities to hit the
    // cap in donated jobs. Include races with competing orientations.
    let p = Puzzle::parse("------\n1.....\n......\n......\n......\n.....1\n------").unwrap();
    let q = SolutionQuery {
        require_used: vec![(2, 2)],
        max_solutions: Some(12),
        ..SolutionQuery::default()
    };
    let opts = Options {
        threads: 4,
        ..Options::none()
    };
    let mut steals = 0;
    for i in 0..8 {
        let out = solve_query(&p, i, &opts, &q).unwrap();
        steals += out.steals;
        assert_eq!(out.solutions, 12);
        assert!(!out.complete);
        let race = solve_race_query(&p, 2, &opts, &q).unwrap();
        steals += race.outcome.steals;
        assert_eq!(race.outcome.solutions, 12);
        assert!(!race.outcome.complete);
    }
    assert!(steals > 0);
}

#[test]
fn required_beyond_early_completion_and_wide_pairs() {
    let p = Puzzle::parse("----\n11..\n....\n....\n....\n----").unwrap();
    let q = SolutionQuery {
        forbid_edges: vec![((0, 0), (0, 1))],
        require_used: vec![(2, 2)],
        ..SolutionQuery::default()
    };
    assert!(!raw_solutions(&p).iter().any(|s| matches_query(&p, s, &q)));
    let none = solve_query(&p, 0, &Options::none(), &q).unwrap();
    assert!(none.complete && none.solutions == 0 && none.steps == 0);

    // Exercise the 64-bit pair-mask boundary and the last supported label.
    for pairs in [64, 254] {
        let width = 32;
        let height = (2 * pairs as usize).div_ceil(width);
        let mut cells = vec![0; width * height];
        let mut known = vec![0; cells.len()];
        for id in 0..pairs {
            let i = 2 * id as usize;
            cells[i..i + 2].fill(id + 1);
            known[i..i + 2].copy_from_slice(&[2, 8]);
        }
        let p = Puzzle {
            width,
            height,
            pairs: pairs as usize,
            cells,
        };
        let opts = Options {
            threads: 2,
            cut: 1,
            memo_bits: 4,
            ..Options::none()
        };
        let mut q = SolutionQuery {
            known_solution: Some(known),
            ..SolutionQuery::default()
        };
        let out = solve_race_query(&p, 2, &opts, &q).unwrap().outcome;
        assert!(out.complete && out.solutions == 1 && out.different_solution.is_none());
        q.require_used.push((0, 0));
        let out = solve_query(&p, 5, &opts, &q).unwrap();
        // At 254 pairs the four trailing blanks allow detours from the row above.
        let all = raw_solutions(&p);
        let different = all
            .iter()
            .any(|links| Some(links) != q.known_solution.as_ref());
        assert_eq!(different, pairs == 254);
        assert_eq!(out.complete, !different);
        assert_eq!(out.different_solution.is_some(), different);
        if let Some(witness) = out.different_solution {
            assert!(all.contains(&witness) && Some(witness) != q.known_solution);
        }
        q.forbid_edges.push(((1, 0), (0, 0)));
        let none = solve_query(&p, 7, &opts, &q).unwrap();
        assert!(none.complete && none.solutions == 0);
    }
}

#[test]
fn answer_json_and_query_validation() {
    let p = Puzzle::parse("--\n11\n..\n--").unwrap();
    let pretty = r#"{ "links" : [4, 4, 3, 9], "height": 2, "width":2 }"#;
    assert_eq!(p.parse_answer_json(pretty).unwrap(), [4, 4, 3, 9]);
    for bad in [
        pretty.replace("\"width\":2", "\"width\":1"),
        pretty.replace("4, 4, 3, 9", "2, 8"),
        pretty.replace("4, 4, 3, 9", "2, 8, 3, 9"),
        pretty.replace("4, 4, 3, 9", "1, 1, 0, 0"),
        pretty.replace("4, 4, 3, 9", "16, 8, 0, 0"),
        pretty.replace("4, 4, 3, 9", "4, 4, 3, 09"),
        pretty.replace("3, 9", "3, 9,"),
        pretty.replace("\"width\":2", "\"height\":2"),
        format!("{pretty}x"),
    ] {
        assert!(p.parse_answer_json(&bad).is_err(), "{bad}");
    }
    let loop_board = Puzzle::parse("----\n11..\n....\n----").unwrap();
    assert!(loop_board
        .parse_answer_json(&loop_board.answer_json(&[2, 8, 6, 12, 0, 0, 3, 9]))
        .is_err());
    for q in [
        SolutionQuery {
            max_solutions: Some(0),
            ..SolutionQuery::default()
        },
        SolutionQuery {
            forbid_edges: vec![((0, 0), (1, 1))],
            ..SolutionQuery::default()
        },
        SolutionQuery {
            require_used: vec![(2, 0)],
            ..SolutionQuery::default()
        },
        SolutionQuery {
            known_solution: Some(vec![0; 4]),
            ..SolutionQuery::default()
        },
    ] {
        assert!(solve_query(&p, 0, &Options::none(), &q).is_err());
        assert!(solve_race_query(&p, 2, &Options::none(), &q).is_err());
    }
}

#[test]
fn cli_query_flags_output_and_errors() {
    let url = "p?numlin/2/2/11h";
    let known = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/tests/fixtures/known_adjacent.json"
    );
    let run = |args: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_rowscan_dfs"))
            .args(["--memo", "6"])
            .args(args)
            .arg(url)
            .output()
            .unwrap()
    };
    let ok = |args: &[&str]| {
        let output = run(args);
        assert!(
            output.status.success(),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        String::from_utf8(output.stdout).unwrap()
    };
    let plain = ok(&["--answer-json"]);
    assert!(!plain.contains("different:") && !plain.contains("complete:"));
    assert_eq!(
        plain.lines().last().unwrap(),
        include_str!("fixtures/known_adjacent.json").trim()
    );
    let constrained = ok(&["--forbid-edge", "1,0,0,0", "--answer-json"]);
    assert!(constrained.contains("solutions: 1\n") && constrained.contains("[4,4,3,9]"));
    assert!(!constrained.contains("complete:") && !constrained.contains("different:"));
    let capped = ok(&["--max-solutions", "1", "--threads", "2"]);
    assert!(capped.contains("solutions: 1\n") && capped.contains("complete: false\n"));
    let same = ok(&["--known-solution", known, "--answer-json"]);
    assert!(same.contains("different: false\n") && !same.contains('{'));
    let limited = ok(&["--known-solution", known, "--max-solutions", "1"]);
    assert!(limited.contains("different: unknown\n") && limited.contains("complete: false\n"));
    let witness = ok(&[
        "--race",
        "2",
        "--threads",
        "2",
        "--diag-shortcut",
        "--cut",
        "1",
        "--known-solution",
        known,
        "--require-used",
        "1,0",
        "--require-used",
        "0,1",
        "--forbid-edge",
        "0,0,1,0",
        "--forbid-edge",
        "1,0,0,0",
        "--answer-json",
    ]);
    assert!(
        witness.contains("different: true\n")
            && witness.ends_with("{\"width\":2,\"height\":2,\"links\":[4,4,3,9]}\n")
    );
    let finished = ok(&["--max-solutions", "2", "--all-directions"]);
    assert_eq!(
        finished.lines().filter(|l| *l == "complete: true").count(),
        8
    );
    for args in [
        vec!["--max-solutions", "0"],
        vec!["--max-solutions", "-1"],
        vec!["--max-solutions", "18446744073709551616"],
        vec!["--forbid-edge", "0,0,2,0"],
        vec!["--forbid-edge", "0,0,1,1"],
        vec!["--forbid-edge", "0,0,0,0"],
        vec!["--require-used", "0"],
        vec!["--require-used", "0,0,1"],
        vec!["--require-used", "-1,1"],
        vec!["--known-solution", "tests/fixtures/no-such-answer.json"],
    ] {
        assert_eq!(run(&args).status.code(), Some(2), "{args:?}");
    }
}
