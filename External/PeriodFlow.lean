import PeriodResidue
import PeriodSplit
import PeriodBudget

/-! Finite harmonic budget with no infinite harmonic series or limiting argument. -/
namespace PeriodFlow
open Filter Finset Classical CrossScale Erdos1135.Tao SyracuseBalance StreamEdge PeriodMoment
noncomputable section

def massSum (n : ℕ) := ∑ x ∈ period n, v n x
def correction (n : ℕ) := ∑ x ∈ period n, v n x / (3*x+1)
def outer (n : ℕ) := ∑ y ∈ Ioc (3^n) (2*3^n), v n y

theorem target {n x : ℕ} (h : x ∈ period n) : T x ∈ Icc 1 (3^(n+1)) := by
  obtain ⟨a,b,c⟩ := mem_period.mp h
  rw [mem_Icc,pow_succ]
  unfold T
  split <;> omega

theorem cast_iff {n x y : ℕ} (h : x ∈ period n) (k : y ∈ Icc 1 (3^(n+1))) :
    syracStep n (x : Z n) 1 = (y : Z (n+1)) ↔ T x = y := by
  rw [← SyracusePair.up n x (mem_period.mp h).2.2, ZMod.natCast_eq_natCast_iff]
  constructor
  · intro p
    obtain ⟨a,b⟩ := mem_Icc.mp (target h)
    obtain ⟨c,d⟩ := mem_Icc.mp k
    have u := Nat.ModEq.sub_right a c p
    have eq := u.eq_of_lt_of_lt (by omega) (by omega)
    omega
  rintro rfl
  exact Nat.ModEq.refl _

theorem row {n y : ℕ} (k : y ∈ Icc 1 (3^(n+1))) :
    v (n+1) y = v (n+1) (2*y) +
      ∑ x ∈ period n, if T x = y then v n x - v n x / (3*x+1) else 0 := by
  have e := balance n (y : Z (n+1))
  rw [← PeriodResidue.sum_period n] at e
  have q : (y : ℝ) ≠ 0 := by exact_mod_cast (show y ≠ 0 by have := (mem_Icc.mp k).1; omega)
  let a := (3:ℝ)^(n+1) / (2*y)
  have b := congrArg (fun r : ℝ => a*r) e
  dsimp only at b
  rw [mul_add, mul_sum] at b
  have left : a * (2*P (n+1) y) = v (n+1) y := by
    unfold v rho a
    field_simp
  have right : a * P (n+1) (2*(y : Z (n+1))) = v (n+1) (2*y) := by
    unfold v rho a
    push_cast
    ring
  rw [left,right] at b
  rw [b]
  congr 1
  apply sum_congr rfl
  intro x h
  simp only [cast_iff h k]
  split
  · rename_i eq
    obtain ⟨p,_,o⟩ := mem_period.mp h
    have u : 2*y=3*x+1 := by rw [← eq];unfold T;split <;> omega
    have z : 2*(y:ℝ)=3*x+1 := by exact_mod_cast u
    have X : (x:ℝ) ≠ 0 := by exact_mod_cast p.ne'
    unfold a v rho
    rw [z,pow_succ]
    field_simp
    ring
  simp

theorem step (n : ℕ) :
    massSum (n+1) + correction n = massSum n + outer (n+1) := by
  have s := sum_congr (s₁ := Icc 1 (3^(n+1))) rfl (fun y h => row (n := n) h)
  rw [sum_add_distrib, sum_comm (s := Icc 1 (3^(n+1))) (t := period n)] at s
  have f : (∑ x ∈ period n, ∑ y ∈ Icc 1 (3^(n+1)),
      if T x = y then v n x - v n x / (3*x+1) else 0) = massSum n - correction n := by
    rw [massSum, correction, ← sum_sub_distrib]
    apply sum_congr rfl
    intro x h
    simp [target h]
  rw [f] at s
  have g := PeriodSplit.split (n+1) (v (n+1))
  unfold massSum outer at *
  linarith only [s,g]

theorem linear (n : ℕ) : massSum n ≤ (n : ℝ) + 1 := by
  induction n with
  | zero =>
    have e : period 0 = {1} := by decide
    have a := PeriodResidue.total 0
    rw [e, sum_singleton, pow_zero] at a
    simp [massSum, e, v, a]
  | succ n h =>
    have u : outer (n+1) ≤ 1 :=
      PeriodResidue.interval _ _ (fun _ a => mem_Ioc.mp a)
    have p : 0 ≤ correction n :=
      sum_nonneg (fun x _ => div_nonneg (v_nonneg n x) (by positivity))
    rw [Nat.cast_succ]
    linarith only [step n,h,p,u]

theorem telescope (N : ℕ) :
    massSum N + (∑ n ∈ range N, correction n) =
      massSum 0 + ∑ n ∈ range N, outer (n+1) := by
  induction N with
  | zero => simp
  | succ N h =>
    rw [sum_range_succ,sum_range_succ]
    linarith only [step N,h]

theorem criterion {d : ℕ → ℕ} (g : Tendsto d atTop atTop) :
    (∀ e : ℝ, 0 < e → ∀ᶠ i in atTop, PeriodTail.small (d i) e) ↔
    (∀ e : ℝ, 0 < e → ∀ᶠ i in atTop, PeriodBudget.cost (d i) < e * d i) := by
  apply PeriodBudget.equivalence
  filter_upwards [g.eventually (eventually_ge_atTop 1)] with i h
  have p : (1:ℝ) ≤ d i := by exact_mod_cast h
  change massSum (d i) ≤ _
  linarith only [p,linear (d i)]

#print axioms row
#print axioms step
#print axioms linear
#print axioms telescope
#print axioms criterion
end
end PeriodFlow
