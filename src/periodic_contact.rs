//! Periodic representative check on disjoint, numbered path segments.
use super::{Board, CutState, SolutionQuery};
use crate::contact_check::{classify,Contact};
use std::cell::RefCell;
use std::sync::atomic::{AtomicU64,Ordering};

static COUNTS:[AtomicU64;5]=[const {AtomicU64::new(0)};5];
pub fn contact_period_totals()->[u64;5]{
    std::array::from_fn(|i|COUNTS[i].load(Ordering::Relaxed))
}
#[derive(Default)]
struct Scratch {
    slot:Vec<usize>, index:Vec<usize>, starts:Vec<usize>, lengths:Vec<usize>,
    occupied:Vec<usize>, contacts:Vec<(usize,usize,usize,usize,usize)>,
    rows:Vec<Vec<Contact>>,
}
thread_local! { static SCRATCH: RefCell<Scratch> = RefCell::default(); }

// The two local routes retain their four ends. Only cells already occupied by the
// two segments are used. Unassigned suffixes can therefore be attached unchanged.
fn has_shorter_exchange(rows:&[Vec<Contact>])->bool{
    for (i,first) in rows.iter().enumerate(){
        if first.is_empty(){continue;}
        let (mut low,mut high): (Option<Contact>,Option<Contact>)=(None,None);
        for last in &rows[i+1..]{
            if let (Some(lo),Some(hi))=(low,high){
                for x in first{for y in last{
                    if lo.b < x.b.min(y.b) && x.b.max(y.b) < hi.b &&
                        y.a-x.a + hi.b-lo.b > lo.a.abs_diff(hi.a) + x.b.abs_diff(y.b) + 4 {
                        return true;
                    }
                }}
            }
            for &c in last{
                if low.is_none_or(|p|c.b<p.b){low=Some(c);}
                if high.is_none_or(|p|p.b<c.b){high=Some(c);}
            }
        }
    }
    false
}

impl Scratch {
    fn collect_path<C:CutState>(&mut self,b:&Board<C>,start:usize){
        if self.slot[start]!=usize::MAX || b.edges(start)&15==0 {return;}
        let begin=self.occupied.len();
        let slot=self.starts.len();
        let (mut c,mut back)=(start,0u8);
        loop {
            self.slot[c]=slot;
            self.index[c]=self.occupied.len()-begin;
            self.occupied.push(c);
            let forward=b.edges(c)&15&!back;
            if forward==0{break;}
            debug_assert!(forward.is_power_of_two());
            let d=forward.trailing_zeros() as usize;
            c=b.neighbor(c,d);
            back=1<<((d+2)%4);
        }
        self.starts.push(start);
        self.lengths.push(self.occupied.len()-begin);
    }

    fn examine<C:CutState>(&mut self,b:&Board<C>,only:Option<(usize,usize)>)->Option<(usize,usize)>{
        self.slot.resize(b.edge.len(),usize::MAX);
        self.index.resize(b.edge.len(),0);
        self.slot.fill(usize::MAX);
        self.occupied.clear();self.starts.clear();self.lengths.clear();self.contacts.clear();
        if let Some((a,z))=only{
            self.collect_path(b,a);
            self.collect_path(b,z);
        }else{
            for &start in &b.shared.contact_starts{self.collect_path(b,start);}
        }
        for &c in &self.occupied{
            let a=self.slot[c];
            if self.lengths[a]<3 {continue;}
            for d in 0..4{
                let n=b.neighbor(c,d);
                let z=self.slot[n];
                if z==usize::MAX || z<=a || self.lengths[z]<3 ||
                    b.shared.clue[self.starts[a]]==b.shared.clue[self.starts[z]] {continue;}
                self.contacts.push((a,z,self.index[c],self.index[n],d));
            }
        }
        self.contacts.sort_unstable();
        let mut pos=0;
        while pos<self.contacts.len(){
            let (a,z,_,_,_)=self.contacts[pos];
            let end=pos+self.contacts[pos..].partition_point(|v|(v.0,v.1)==(a,z));
            let group=&self.contacts[pos..end];
            if group.len()>=4 {
                for swap in [false,true]{
                    let (owner,other)=if swap{(z,a)}else{(a,z)};
                    let (al,bl)=(self.lengths[owner],self.lengths[other]);
                    // A completed line can be traversed from either clue. An open
                    // arm has a single source, so its order begins at that clue.
                    let af=b.done[b.shared.clue[self.starts[owner]] as usize]!=0;
                    let bf=b.done[b.shared.clue[self.starts[other]] as usize]!=0;
                    for ar in 0..=usize::from(af){for br in 0..=usize::from(bf){
                        self.rows.resize_with(al.max(self.rows.len()),Vec::new);
                        let rows=&mut self.rows[..al];
                        rows.iter_mut().for_each(Vec::clear);
                        for &(_,_,x,y,_) in group{
                            let (x,y)=if swap{(y,x)}else{(x,y)};
                            let x=if ar==0{x}else{al-1-x};
                            let y=if br==0{y}else{bl-1-y};
                            rows[x].push(Contact{a:x,b:y});
                        }
                        if classify(rows,al,bl).is_some() && has_shorter_exchange(rows){
                            return Some((self.starts[owner],self.starts[other]));
                        }
                    }}
                }
            }
            pos=end;
        }
        None
    }
}

impl<C:CutState> Board<C>{
    pub(super) fn periodic_contact(&mut self,q:&SolutionQuery)->bool{
        if self.remaining==0 || C::CONSTRAINED{return false;}
        let only=self.contact_pair;
        if only.is_none() && self.steps < self.contact_next.max(q.contact_period){return false;}
        COUNTS[usize::from(only.is_some())].fetch_add(1,Ordering::Relaxed);
        let hit=SCRATCH.with(|s|s.borrow_mut().examine(self,only));
        self.contact_pair=if q.contact_recover{hit}else{None};
        self.contact_next=self.steps.saturating_add(q.contact_period);
        if let Some((a,b))=hit{
            COUNTS[2+usize::from(only.is_some())].fetch_add(1,Ordering::Relaxed);
            if self.done[self.shared.clue[a] as usize]==0 || self.done[self.shared.clue[b] as usize]==0{
                COUNTS[4].fetch_add(1,Ordering::Relaxed);
            }
            return true;
        }
        false
    }
}