-- Lean 4.30.0-rc2. All positive inputs, one observation clock.
import GuardArmLayers
namespace GuardArmCommon
open CrossScale Clock24 ChargeLanding GateTest GuardArmLayers PrimitiveRoots WordCover Filter
open GuardArmDrift

theorem late {T x j : ℕ} (g : Test T x) (p : 0<x)
    (v : run (x+1) j=1) : 5*T+16≤4*j := by
  have w := (witness p g).2.1
  have l : T<j := Nat.lt_of_not_ge fun b => w j b v
  have q := g.2
  by_cases a : j≤10*T
  · have f : run (run (x+1) T) (j-T)=1 := by
      rw [← shifted,Nat.add_sub_of_le l.le,v]
    rw [show 9*T=(j-T)+(10*T-j) by omega,splitOdds,f] at q
    have b (n : ℕ) : odds (run (x+1) T) n≤n := by
      induction n with
      | zero => exact Nat.le_refl _
      | succ n ih => rw [odds];omega
    have := b (j-T)
    have := tail (10*T-j)
    omega
  have b (n : ℕ) : odds (run (x+1) T) n≤n := by
    induction n with
    | zero => exact Nat.le_refl _
    | succ n ih => rw [odds];omega
  have := b (9*T)
  omega

theorem support {T x : ℕ} (g : Test T x) : x≤2^(T+1) := by
  have u := (AdjacentBand.lower x T).trans (Nat.mul_le_mul_left _ g.1)
  rw [← pow_succ] at u
  exact u

noncomputable def allRows (T : ℕ) := layers T (T+2)

theorem mono (T : ℕ) {A B : ℕ} (l : A≤B) : layers T A≤layers T B :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono l)
    (fun _ _ _ => by unfold row;positivity)

theorem anyGrowth (bad : ∃ x, 0<x ∧ ¬Converges x) (H : ℕ → ℕ)
    (g : Tendsto H atTop atTop) :
    Tendsto (fun T => layers T (H T)) atTop atTop := by
  apply tendsto_atTop.2
  intro C
  obtain ⟨n,b⟩ := unbounded bad C
  filter_upwards [b,g.eventually (eventually_ge_atTop n)] with T l u
  exact l.le.trans (mono T u)

theorem divergence (bad : ∃ x, 0<x ∧ ¬Converges x) :
    Tendsto allRows atTop atTop :=
  anyGrowth bad _ (tendsto_atTop.2 fun n => by
    filter_upwards [eventually_ge_atTop n] with t l;omega)

theorem cutoff {h T : ℕ} (l : T+2≤h) : row T h=0 := by
  have z (n : ℕ) : tally (fun x => 2^h≤x ∧ Test T x) n=0 := by
    unfold tally
    induction n with
    | zero => rfl
    | succ n ih =>
      have u : ¬(2^h≤n ∧ Test T n) := by
        rintro ⟨b,f⟩
        have v := support f
        have w := Nat.pow_le_pow_right (by decide : 0<2) l
        rw [pow_succ 2 (T+1)] at w
        have := Nat.two_pow_pos (T+1)
        omega
      rw [OddCharge.bill,ih];simp [bit,u]
  unfold row;rw [z];simp

theorem full {T H : ℕ} (l : T+2≤H) : layers T H=allRows T := by
  induction H,l using Nat.le_induction with
  | base => rfl
  | succ H l ih =>
    unfold layers at *
    rw [Finset.sum_range_succ,ih,cutoff l,add_zero]

#print axioms late
#print axioms divergence
#print axioms full
end GuardArmCommon
