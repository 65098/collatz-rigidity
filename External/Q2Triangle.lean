-- Lean 4.30.0-rc2. All lags including zero, assuming only an eventual floor.
import PeriodPropagation
namespace Q2Triangle
open CrossScale Q1Retention PeriodMoment PeriodSpine PeriodPropagation Filter
noncomputable section

theorem parent {y : ℕ} (a : y%3≠0) :
    ∃ x : ℕ, x%2=1 ∧ x%3≠0 ∧ (T x=y ∨ T x=2*y ∨ T x=4*y ∨ T x=8*y) := by
  by_cases u : y%3=2
  · by_cases h : (2*y-1)/3%3=0
    · refine ⟨(8*y-1)/3,by omega,by omega,Or.inr (Or.inr (Or.inl ?_))⟩
      unfold T; split <;> omega
    refine ⟨(2*y-1)/3,by omega,h,Or.inl ?_⟩
    unfold T; split <;> omega
  by_cases h : (4*y-1)/3%3=0
  · refine ⟨(16*y-1)/3,by omega,by omega,Or.inr (Or.inr (Or.inr ?_))⟩
    unfold T; split <;> omega
  refine ⟨(4*y-1)/3,by omega,h,Or.inr (Or.inl ?_)⟩
  unfold T; split <;> omega

theorem pos (n y : ℕ) (a : y%3≠0) : 0 < v n y := by
  induction n generalizing y with
  | zero =>
    rw [v,PeriodPath.init]
    have : 0<y := by omega
    positivity
  | succ n ih =>
    obtain ⟨x,b,c,h⟩ := parent a
    have r := PeriodPath.move n x
    rw [b,Q1PortBudget.stepWeight,if_neg (by omega)] at r
    have p : 0<x := by omega
    have k := lt_of_lt_of_le (mul_pos (by positivity) (ih x c)) r
    have j := PeriodPath.even (n+1) y
    have l := (PeriodPath.even (n+1) (2*y)).trans j
    have m := (PeriodPath.even (n+1) (2*(2*y))).trans l
    rcases h with h|h|h|h
    · rwa [h] at k
    · rw [h] at k; exact k.trans_le j
    · rw [show T x=2*(2*y) by omega] at k; exact k.trans_le l
    · rw [show T x=2*(2*(2*y)) by omega] at k; exact k.trans_le m

theorem allTimes {x : ℕ} (u : x%3≠0) {t : ℝ} (p : 0<t)
    (b : ∀ᶠ n in atTop, t ≤ v n x) : ∃ c : ℝ, 0<c ∧ ∀ n, c ≤ v n x := by
  obtain ⟨N,h⟩ := eventually_atTop.1 b
  clear b
  induction N generalizing t with
  | zero => exact ⟨t,p,fun n => h n (Nat.zero_le _)⟩
  | succ N ih =>
    have small : ∃ c : ℝ, 0<c ∧ ∀ n ≥ N, c ≤ v n x := by
      refine ⟨min t (v N x),lt_min p (pos N x u),fun n hn => ?_⟩
      by_cases g : n=N
      · rw [g]; exact min_le_right .. 
      exact (min_le_left ..).trans (h n (by omega))
    obtain ⟨c,r,s⟩ := small
    exact ih r s

theorem triangle {x : ℕ} (u : x%3≠0) (a : x%2=1) (h : Function.Injective (run x))
    {t : ℝ} (p : 0<t) (b : ∀ᶠ n in atTop, t ≤ v n x) :
    ∃ c : ℝ, 0<c ∧ ∀ i n : ℕ, i ≤ n → c ≤ v n (S^[i] x) := by
  obtain ⟨c,r,s⟩ := allTimes u p b
  have z : 0<x := by omega
  refine ⟨saved*c,mul_pos saved_pos r,fun i n j => ?_⟩
  have k := push z a (n-i) i
  rw [Nat.sub_add_cancel j] at k
  exact (mul_le_mul (retained z i 0 (inj z h).injOn (fun _ _ => Nat.zero_le _))
    (s _) r.le (saved_pos.le.trans (retained z i 0 (inj z h).injOn (fun _ _ => Nat.zero_le _)))).trans k
#print axioms pos
#print axioms triangle
end
end Q2Triangle
