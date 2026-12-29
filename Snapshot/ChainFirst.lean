-- Lean 4.19.0. Requires DelayChain and PairTrace.First (asymmetric).
import DelayChain
import PairTrace
namespace ChainFirst
open DelayChain PairTrace SharedTrace ExitDeadline CrossScale Clock24 FloorVisits MobileTail
open OddCharge PrimitiveRoots WordCover FloorUnion FloorRoot Classical ChargeLanding

-- Gate is independent of the comparison list.
def Gate (N h k m i : Nat) :=
  ∃ z t y r, Landing (2^h) (N+i) z t ∧ Landing (2^(level h k m)) (N+i) y r ∧
    r+m*(9*k+1)≤t

theorem gates (D h J k m w T : Nat)
    (big : level h k m<D) (start : 2≤J) (margin : 3*J≤k) (g : 9*k≤h)
    (cut : D+1-w*(J-1)≤h) (depth : w*(J-1)+9*J≤D+1)
    (time : T=w*(9*J)) (cap : 2*T<2^(D+1-w*(J-1))) :
    20^J*tally (fun i => ¬Gate (2^D) h k m i) (2^D) ≤
      fee D J k T*m + w*budget (D+1) J T := by
  let L := D+1-w*(J-1)
  have e : 2^L≤2^h := Nat.pow_le_pow_right (by decide) cut
  have a : tally (fun i => ¬Gate (2^D) h k m i) (2^D) ≤
      tally (Fail h k m (2^D) T J) (2^D)+tally (Late (2^D) T L) (2^D) := by
    unfold tally
    rw [← TripleAverage.add]
    apply HubVariance.mono
    intro i _
    by_cases u : Fail h k m (2^D) T J i
    · unfold bit; rw [if_pos u];split <;> omega
    by_cases v : Late (2^D) T L i
    · unfold bit; rw [if_pos v];split <;> omega
    obtain ⟨z,t,p,q⟩ := (firstOrLate (D:=D) (n:=T) (i:=i)
      (show 2^L≤2^h+1 by omega)).resolve_right v
    have high := Nat.pow_le_pow_right (by decide : 0<2) (show level h k m+1≤D by omega)
    rw [Nat.pow_succ] at high
    have : 0<2^(level h k m) := Nat.pow_pos (by decide)
    obtain ⟨y,r,b,c⟩ := chain q p (by omega : 2^(level h k m)<2^D) margin u
    have b : Gate (2^D) h k m i := ⟨z,t,y,r,q,b,c⟩
    simp [bit,b]
  have v := schedule D J w T start depth cap (by omega)
  rw [← time] at v
  apply Nat.le_trans (Nat.mul_le_mul_left _ a)
  rw [Nat.mul_add]
  exact Nat.add_le_add (cost _ _ _ _ _ _ g (by omega) big
    (Nat.le_trans (Nat.le_of_lt cap) e)) v

theorem after {x y z r t b : Nat} (p : run x r=z) (u : ¬Hits z y)
    (e : run x t=run y b) : r<t := by
  apply Nat.lt_of_not_ge
  intro a
  exact u ⟨b+(r-t),by rw [shifted,← e,← shifted,Nat.add_sub_of_le a,p]⟩

theorem strip {x y z v r s t : Nat} (p : run x r=z) (q : run y s=v)
    (u : ¬Hits z y) (w : ¬Hits v x) :
    First x y t ↔ r<t ∧ First z v (t-r) := by
  constructor
  · rintro ⟨⟨b,e⟩,f⟩
    have a := after p u e.symm
    have c := after q w e
    refine ⟨a,⟨b-s,?_⟩,?_⟩
    · rw [← p,← q,← shifted,← shifted,Nat.add_sub_of_le (by omega),
        Nat.add_sub_of_le (by omega),e]
    · rintro j l ⟨d,h⟩
      exact f (r+j) (by omega) ⟨s+d,by rw [shifted,shifted x,q,p,h]⟩
  · rintro ⟨a,⟨b,e⟩,f⟩
    refine ⟨⟨s+b,by rw [shifted,q,e,← p,← shifted,Nat.add_sub_of_le (by omega)]⟩,?_⟩
    rintro j l ⟨d,h⟩
    have c := after p u h.symm
    have g := after q w h
    exact f (j-r) (by omega) ⟨d-s,by rw [← q,← p,← shifted,← shifted,
      Nat.add_sub_of_le (by omega),Nat.add_sub_of_le (by omega),h]⟩

theorem clocks {x y z v r s t b : Nat} (p : run x r=z) (q : run y s=v)
    (u : ¬Hits z y) (w : ¬Hits v x) (e : run x t=run y b) :
    r<t ∧ s<b ∧ run z (t-r)=run v (b-s) ∧
    odds x t=odds x r+odds z (t-r) ∧ odds y b=odds y s+odds v (b-s) := by
  have a := after p u e
  have c := after q w e.symm
  have m := splitOdds x r (t-r)
  have n := splitOdds y s (b-s)
  rw [Nat.add_sub_of_le (by omega),p] at m
  rw [Nat.add_sub_of_le (by omega),q] at n
  exact ⟨a,c,by rw [← p,← q,← shifted,← shifted,Nat.add_sub_of_le (by omega),
      Nat.add_sub_of_le (by omega),e],m,n⟩
#print axioms gates
#print axioms strip
#print axioms clocks
end ChainFirst
