//! Short cuts from a numbered endpoint to the physical rim of the board.
use super::{bit, opposite, Board, CutState, WALL};
use std::sync::Arc;

const PERIOD: u16 = 400;
const MAX_RAY: usize = 5;

#[derive(Clone)]
pub(super) struct RimProbe {
    rim: Arc<[usize]>,
    skip: u16,
    pub(super) checks: u64,
    pub(super) hits: u64,
}

#[derive(Clone, Copy, Default)]
struct Labels([u128; 2]);

impl Labels {
    fn insert(&mut self, n: usize) {
        self.0[n / 128] |= 1 << (n % 128);
    }
    fn remove(&mut self, n: usize) {
        self.0[n / 128] &= !(1 << (n % 128));
    }
    fn intersect(self, other: Self) -> Self {
        Self([self.0[0] & other.0[0], self.0[1] & other.0[1]])
    }
    fn len(self) -> usize {
        (self.0[0].count_ones() + self.0[1].count_ones()) as usize
    }
}

enum Deduction {
    Impossible,
    Edges(Vec<(usize, usize)>),
}

impl<C: CutState> Board<C> {
    pub(super) fn begin_rim_probe(&mut self) {
        let (w, h, s) = (self.shared.width, self.shared.height, self.shared.stride);
        if C::CONSTRAINED || w < 2 || h < 2 {
            return;
        }
        let mut rim = Vec::with_capacity(2 * (w + h) - 4);
        rim.extend((1..=w).map(|x| s + x));
        rim.extend((2..=h).map(|y| y * s + w));
        rim.extend((1..w).rev().map(|x| h * s + x));
        rim.extend((2..h).rev().map(|y| y * s + 1));
        self.rim_probe = Some(RimProbe {
            rim: rim.into(),
            skip: 0,
            checks: 0,
            hits: 0,
        });
    }

    pub(super) fn apply_sampled_rim(&mut self) -> bool {
        let Some(probe) = self.rim_probe.as_mut() else {
            return false;
        };
        if probe.skip != 0 {
            probe.skip -= 1;
            return false;
        }
        probe.skip = PERIOD - 1;
        probe.checks += 1;
        let result = self.rim_deduction(&self.rim_probe.as_ref().unwrap().rim);
        match result {
            Deduction::Impossible => self.fail(),
            Deduction::Edges(edges) => {
                if edges.is_empty() {
                    return false;
                }
                for (c, d) in edges {
                    self.set_line(c, d);
                }
            }
        }
        self.rim_probe.as_mut().unwrap().hits += 1;
        true
    }

    fn rim_deduction(&self, rim: &[usize]) -> Deduction {
        let contacts: Vec<_> = rim
            .iter()
            .enumerate()
            .filter_map(|(rank, &c)| {
                let state = self.state(c);
                (state != 0 && state != WALL).then_some((rank, (state & 255) as usize))
            })
            .collect();
        let mut edges = Vec::new();
        for &(anchor, owner) in &contacts {
            if self.done[owner] != 0 {
                continue;
            }
            for id in [owner, owner | 256] {
                let start = self.end_pos[id] as usize;
                for d in 0..4 {
                    let mut ray = [0; MAX_RAY];
                    let mut q = start;
                    let mut len = 0;
                    while len < MAX_RAY && self.shared.clue[self.neighbor(q, d)] != WALL {
                        q = self.neighbor(q, d);
                        ray[len] = q;
                        len += 1;
                    }
                    if self.shared.clue[self.neighbor(q, d)] != WALL {
                        continue;
                    }
                    let end = self.rim_rank(q);
                    if end == anchor {
                        continue;
                    }
                    let (lo, hi) = (anchor.min(end), anchor.max(end));
                    let mut inside = Labels::default();
                    let mut outside = Labels::default();
                    for &(pos, n) in &contacts {
                        if lo < pos && pos < hi {
                            inside.insert(n);
                        }
                        if pos < lo || hi < pos {
                            outside.insert(n);
                        }
                    }
                    // The owner's path from its rim contact to its endpoint, followed
                    // by the ray, joins two rim positions. Any label touching both
                    // open arcs between them must meet the ray (paths are disjoint).
                    let mut needed = inside.intersect(outside);
                    needed.remove(owner);
                    let demand = needed.len();
                    if demand == 0 {
                        continue;
                    }
                    let slots = &ray[..len];
                    let mut free = 0;
                    for &c in slots {
                        match self.state(c) {
                            0 => free += 1,
                            WALL => {}
                            label => needed.remove((label & 255) as usize),
                        }
                    }
                    if needed.len() > free {
                        return Deduction::Impossible;
                    }
                    // Each slot must carry a different line. Ordinary cells cannot
                    // turn along the ray: the next slot, endpoint or wall blocks it.
                    if demand != len || slots.iter().any(|&c| self.shared.clue[c] != 0) {
                        continue;
                    }
                    for &c in slots {
                        for t in [(d + 1) % 4, (d + 3) % 4] {
                            let e = self.edges(c);
                            if e & (bit(t) << 4) != 0 {
                                return Deduction::Impossible;
                            }
                            if e & bit(t) == 0 {
                                let n = self.neighbor(c, t);
                                edges.push(if c < n { (c, t) } else { (n, opposite(t)) });
                            }
                        }
                    }
                }
            }
        }
        edges.sort_unstable();
        edges.dedup();
        Deduction::Edges(edges)
    }

    // Same clockwise order as begin_rim_probe, counting each corner once.
    fn rim_rank(&self, c: usize) -> usize {
        let (w, h, s) = (self.shared.width, self.shared.height, self.shared.stride);
        let (x, y) = (c % s, c / s);
        if y == 1 {
            x - 1
        } else if x == w {
            w + y - 2
        } else if y == h {
            w + h - 2 + w - x
        } else {
            debug_assert_eq!(x, 1);
            2 * w + h - 3 + h - y
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::Puzzle;
    fn fixture() -> Board {
        let p = Puzzle::parse("-----\n..1..\n.....\n.2...\n.....\n.1.2.\n-----\n").unwrap();
        let mut b = Board::new(&p);
        b.begin_rim_probe();
        b
    }
    #[test]
    fn saturated_slot_needs_vertical_edges() {
        let mut b = fixture();
        let c = 3 * b.shared.stride + 1;
        assert!(b.apply_sampled_rim());
        assert_eq!(b.edges(c) & 5, 5);
        assert_eq!(b.rim_probe.as_ref().unwrap().hits, 1);
    }
    #[test]
    fn blocked_slot_is_impossible() {
        let mut b = fixture();
        let c = 3 * b.shared.stride + 1;
        b.make_unused(c);
        assert!(b.consistent);
        assert!(b.apply_sampled_rim());
        assert!(!b.consistent);
    }
    #[test]
    fn consecutive_checks_do_not_credit_an_existing_line() {
        let mut b = fixture();
        assert!(b.apply_sampled_rim());
        assert!(b.consistent);
        for _ in 0..PERIOD {
            assert!(!b.apply_sampled_rim());
        }
        let p = b.rim_probe.as_ref().unwrap();
        assert_eq!((p.checks, p.hits), (2, 1));
        for (rank, &c) in p.rim.iter().enumerate() {
            assert_eq!(b.rim_rank(c), rank);
        }
    }
}
