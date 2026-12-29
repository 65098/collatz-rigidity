-- Lean 4.19.0, EffectiveFamily and MobileTail. No density inputs.
import EffectiveFamily
import MobileTail
namespace PortSuffix
open EffectiveScale CrossScale Clock24 SharedShell PrimitiveRoots FloorVisits MobileTail

def Quick (d z x : Nat) := ∃ t≤3*d, run x t=z

theorem thin (d z : Nat) (large : 11200000≤d) :
    2^(d/112000)*shell (Quick d z) d ≤ 2^d := by
  let r := d/112000
  have b : 100≤r := by unfold r;omega
  have a (v : Nat) (h : 100≤v) : 112000*(v+1)≤2^v := by
    induction v with
    | zero => omega
    | succ v ih =>
      by_cases w : v+1=100
      · rw [w];decide
      have := ih (by omega)
      rw [Nat.pow_succ];omega
  have u : d≤2^r := Nat.le_trans (by unfold r;omega) (a r b)
  have eq : 2^(r-1)*2=2^r := by rw [← Nat.pow_succ,show (r-1).succ=r by omega]
  apply Nat.le_of_not_gt
  intro p
  have pos : 2^d<2*2^(r-1)*shell (Quick d z) d := by rw [Nat.mul_comm 2,eq]; exact p
  obtain ⟨f,g⟩ := family _ _ d r 2 b (Nat.le_of_eq eq) (by unfold r;omega) u pos
  obtain ⟨s,h,e⟩ := (g.1 0 (by decide)).2
  obtain ⟨t,_,l⟩ := (g.1 1 (by decide)).2
  exact Nat.not_lt_of_ge h (disjoint g (by decide : 0<2) (by decide : 1<2)
    (by decide) (e.trans l.symm)).1

def FastTail (B n d z N i : Nat) :=
  ∃ y, Arrive B n N y i ∧ Quick d z y

theorem transfer (B n d z N W : Nat) (large : 11200000≤d)
    (scale : B+1=2*2^d) (high : B<N) (cap : 2*n≤B) (size : n*(2*N)<B*W) :
    2^(d/112000)*tally (FastTail B n d z N) N ≤ 2*W*(n+1)*2^d := by
  have a : tally (FastTail B n d z N) N ≤ 2*W*(n+1)*shell (Quick d z) d := by
    apply sumCover _ _ (fun j => Arrive B n N (2^d+j))
    · rintro i _ ⟨y,⟨t,h,g⟩,q⟩
      have m := g.2.1
      have l : 2^d≤y := by
        cases t with
        | zero => have e : N+i=y := g.1;omega
        | succ t =>
          have e := g.2.2 t (by omega)
          have k := g.1
          rw [run] at k
          unfold T at k
          split at k <;> omega
      refine ⟨y-2^d,by omega,?_⟩
      rw [Nat.add_sub_of_le l]
      exact ⟨q,t,h,g⟩
    · exact fun j _ _ => perTarget _ _ _ _ _ cap size
  apply Nat.le_trans (Nat.mul_le_mul_left _ a)
  rw [Nat.mul_left_comm]
  exact Nat.mul_le_mul_left _ (thin d z large)
#print axioms thin
#print axioms transfer
end PortSuffix

namespace PortSuffix
open CrossScale Clock24 FloorVisits PrimitiveRoots GateTest

theorem project {B H x y t : Nat} (a : B≤H) (p : Landing H x y t)
    (z : Nat) : (∃ s, Landing B x z s) ↔ ∃ u, Landing B y z u := by
  constructor
  · rintro ⟨s,g⟩
    have l : t≤s := by
      apply Nat.le_of_not_gt
      intro h
      have := p.2.2 s h
      have v := g.2.1
      rw [g.1] at this
      omega
    rw [← p.1]
    refine ⟨s-t,by rw [← shifted,Nat.add_sub_of_le l,g.1],g.2.1,?_⟩
    intro i h
    rw [← shifted]
    exact g.2.2 _ (by omega)
  · rintro ⟨u,g⟩
    refine ⟨t+u,by rw [shifted,p.1,g.1],g.2.1,?_⟩
    intro i h
    by_cases e : i<t
    · exact Nat.lt_of_le_of_lt a (p.2.2 i e)
    rw [show i=t+(i-t) by omega,shifted,p.1]
    exact g.2.2 _ (by omega)

theorem lists (B n d N W m : Nat) (U : Nat → Nat) (large : 11200000≤d)
    (scale : B+1=2*2^d) (high : B<N) (cap : 2*n≤B) (size : n*(2*N)<B*W) :
    2^(d/112000)*tally (fun i => ∃ j<m, FastTail B n d (U j) N i) N ≤
      m*(2*W*(n+1)*2^d) := by
  let R := 2*W*(n+1)*2^d
  let K := 2^(d/112000)
  have pos : 0<K := Nat.pow_pos (by decide)
  have e : tally (fun i => ∃ j<m, FastTail B n d (U j) N i) N ≤ m*(R/K) := by
    rw [Nat.mul_comm m]
    apply GatePacking.union _ (fun j => FastTail B n d (U j) N)
    · exact fun _ _ h => h
    · intro j _
      apply (Nat.le_div_iff_mul_le pos).mpr
      rw [Nat.mul_comm]
      exact transfer _ _ _ _ _ _ large scale high cap size
  apply Nat.le_trans (Nat.mul_le_mul_left _ e)
  rw [Nat.mul_left_comm]
  exact Nat.mul_le_mul_left _ (Nat.mul_div_le R K)
#print axioms project
#print axioms lists
end PortSuffix
