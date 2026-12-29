import Proofs.PrimitiveSieve
import PrimitiveAll

namespace ScreenHorizon
open CrossScale Clock24 OddCharge CentralSupport PrimitiveSieve PrimitiveRoots
open WordCover Classical

theorem cycle (n : Nat) : run 1 n=1 ∨ run 1 n=2 := by
  induction n with
  | zero => exact Or.inl rfl
  | succ n ih => rw [run];rcases ih with h|h <;> rw [h] <;> decide

theorem powerGap (d s : Nat) (g : 1500000≤d) (p : 12*d≤25*s) :
    2^(d*3/4+14) ≤ 3^s := by
  have a := Nat.pow_le_pow_left (by decide : 2^19≤3^12) (s/12)
  rw [← Nat.pow_mul,← Nat.pow_mul] at a
  exact Nat.le_trans (Nat.pow_le_pow_right (by decide : 0<2) (by omega : d*3/4+14≤19*(s/12)))
    (Nat.le_trans a (Nat.pow_le_pow_right (by decide) (by omega)))

theorem late {x d : Nat} (g : 1500000≤d) (high : 2^(d-12)≤x)
    (p : 12*d≤25*odds x d) (t : Nat) (u : t≤d+d*3/4) : run x t≠1 := by
  intro e
  let D := d+d*3/4
  have h : run x D≤2 := by
    rw [← Nat.add_sub_of_le (show t≤D from u),shifted,e]
    rcases cycle (D-t) with q|q <;> omega
  have a := ordered x D
  unfold base top at a
  have r : odds x d ≤ odds x D := by
    unfold D
    rw [ChargeLanding.splitOdds]
    omega
  have s := Nat.mul_le_mul (Nat.le_trans (powerGap _ _ g p)
    (Nat.pow_le_pow_right (by decide) r)) high
  have l := Nat.le_trans s (Nat.le_trans a (Nat.mul_le_mul_left _ h))
  rw [← Nat.pow_add,show d*3/4+14+(d-12)=D+2 by unfold D;omega,Nat.pow_succ,Nat.pow_succ] at l
  have : 0<2^D := Nat.pow_pos (by decide)
  omega

theorem tailCost {d s : Nat} (g : 1500000≤d) (p : 25*s<12*d) :
    2400*d≤cost d s := by
  have t : d ≤ 25*delta d s := by unfold delta;omega
  have v : 2400*25 ≤ delta d s := by omega
  have b := Nat.mul_le_mul_left 2400 t
  rw [← Nat.mul_assoc] at b
  exact Nat.le_trans b (Nat.mul_le_mul_right _ v)

theorem survive {d x : Nat} (g : 1500000≤d) (high : 2^(d-12)≤x)
    (p : 12*d≤25*odds x d) (h : MinimalUnit x) : Screen (d+d*3/4) x := by
  have u : 0<2^(d-12) := Nat.pow_pos (by decide)
  refine ⟨by omega,h.1,?_,late g high p,?_⟩
  · intro r m
    exact (PrimitiveAll.allDepth h).2 r (of_decide_eq_true (List.all_eq_true.mp ReverseSieve.validTable r m))
  · intro y hy t i _ e
    exact Nat.not_le_of_gt hy (h.2 y i t e)

theorem rare (d : Nat) (g : 1500000≤d) :
    2400*tally (fun x => 25*odds x d<12*d) (2^d) ≤ 2^d := by
  have q (n : Nat) : d*(2400*tally (fun x => 25*odds x d<12*d) n) ≤
      bill (fun i => cost d (odds (0+i) d)) n := by
    unfold tally
    induction n with
    | zero => simp [bill]
    | succ n ih =>
      rw [bill,bill,Nat.mul_add,Nat.mul_add,Nat.zero_add n]
      apply Nat.add_le_add ih
      by_cases p : 25*odds n d<12*d
      · simp only [bit,if_pos p,Nat.mul_one,Nat.mul_comm d 2400]
        exact tailCost g p
      · simp [bit,p]
  have a := q (2^d)
  rw [variance] at a
  exact Nat.le_of_mul_le_mul_left a (by omega)

theorem survivors (d : Nat) (g : 1500000≤d) :
    2^d ≤ 1200*tally (Screen (d+d*3/4)) (2^d) := by
  let small := fun x => x<2^(d-12)
  let thin := fun x => 25*odds x d<12*d
  let keep := Screen (d+d*3/4)
  have q : tally MinimalUnit (2^d) ≤
      tally keep (2^d) + tally small (2^d) + tally thin (2^d) := by
    unfold tally
    rw [← TripleAverage.add,← TripleAverage.add]
    apply HubVariance.mono
    intro i _
    by_cases h : MinimalUnit i
    · by_cases a : small i
      · simp [bit,h,a];omega
      by_cases b : thin i
      · simp [bit,h,b]
      have t : keep i := survive g (Nat.le_of_not_gt a) (Nat.le_of_not_gt b) h
      simp [bit,h,t];omega
    · simp [bit,h]
  have r (n : Nat) : tally small n≤min n (2^(d-12)) := by
    unfold tally
    induction n with
    | zero => simp [bill]
    | succ n ih =>
      rw [bill]
      unfold small bit at *
      split <;> omega
  have e : 4096*2^(d-12)=2^d := by
    rw [show 4096=2^12 by decide,← Nat.pow_add,Nat.add_sub_of_le (by omega)]
  have := r (2^d)
  have h := explicitBound d (by omega)
  have t : 2400*tally thin (2^d) ≤ 2^d := rare d g
  unfold keep at q
  omega

theorem requiredDepth {d R : Nat} (g : 1500000≤d)
    (few : 1200*tally (Screen R) (2^d)<2^d) : d+d*3/4<R := by
  apply Nat.lt_of_not_ge
  intro r
  apply Nat.not_lt_of_ge (Nat.le_trans (survivors d g) _) few
  apply Nat.mul_le_mul_left
  apply HubVariance.mono
  intro i _
  by_cases h : Screen (d+d*3/4) i
  · obtain ⟨a,b,c,t,u⟩ := h
    have s : Screen R i := ⟨a,b,c,fun j k => t j (Nat.le_trans k r),
      fun y l p j k => u y l p j (Nat.le_trans k r)⟩
    simp [bit,s];split <;> omega
  · simp [bit,h]
end ScreenHorizon
