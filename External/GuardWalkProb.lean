-- Lean 4.30.0-rc2. Universal finite conditional bound in terms of the initial odd-count gap.
import GuardWalkBurn
namespace GuardWalkProb
open ActiveWalk GuardRankReal
noncomputable section

theorem cool {s : S} {m : ℕ} (v : GuardRankReal.small m s) :
    (0.98:ℝ)^(50*m)*(psi s-100)≤1 := by
  have e : (s.2.natAbs:ℝ)≤4^m := by
    have w : (s.2.natAbs:ℤ)≤4^m := by rw [Int.natCast_natAbs];exact abs_le.mpr v.2
    exact_mod_cast w
  have a : amp s.2≤2^m := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity,by rw [← pow_mul,mul_comm,pow_mul,show (2:ℝ)^2=4 by norm_num];exact e⟩
  have z : psi s≤2^m := by
    unfold psi
    exact (mul_le_of_le_one_left (by unfold amp;positivity)
      (pow_le_one₀ (by norm_num : (0:ℝ)≤0.57) (by norm_num) (n:=s.1))).trans a
  apply (mul_le_mul_of_nonneg_left (show psi s-100≤2^m by linarith)
    (show 0≤(0.98:ℝ)^(50*m) by positivity)).trans
  rw [pow_mul,← mul_pow]
  exact pow_le_one₀ (by positivity) (by norm_num)

def steps (C u m : ℕ) := (C*u)^2+50*m

theorem uniform (D : Budget) {C : ℕ} (c : 58*(153+D.B)≤C)
    {m u : ℕ} {s : S} (v : GuardRankReal.small m s) (p : 1≤u)
    (a : m≤u^2) (b : s.1≤u) :
    tree live (steps C u m) s ≤ 1/2 := by
  have l : 1≤C := by exact_mod_cast (show (1:ℝ)≤C by linarith [D.pos])
  have h : 1≤C*u := Nat.mul_pos l p
  have t := GuardWalkBurn.burn D h (Nat.cast_nonneg (α:=ℝ) u) (50*m) s
  have q : (level s)^2≤(u:ℝ)^2 := by
    unfold level;exact_mod_cast Nat.pow_le_pow_left b 2
  have r : (m:ℝ)≤(u:ℝ)^2 := by exact_mod_cast a
  have e : (1:ℝ)≤u := by exact_mod_cast p
  have f : (u:ℝ)*(101+D.B)≤(u:ℝ)^2*(101+D.B) :=
    mul_le_mul_of_nonneg_right (by nlinarith) (by linarith [D.pos])
  have j := mul_le_mul_of_nonneg_left (cool v) (Nat.cast_nonneg (α:=ℝ) u)
  have y := mul_le_mul_of_nonneg_left c (sq_nonneg (u:ℝ))
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<u*(C*u:ℕ) by exact_mod_cast Nat.mul_pos p h)
  unfold steps
  push_cast at t ⊢
  linarith only [t,f,q,r,j,y]

theorem existsClock : ∃ C : ℕ, ∀ m u : ℕ, ∀ s : S, GuardRankReal.small m s → 1≤u →
    m≤u^2 → s.1≤u → tree live (steps C u m) s ≤ 1/2 := by
  obtain ⟨D⟩ := existsBudget
  obtain ⟨C,p⟩ := exists_nat_gt (58*(153+D.B))
  exact ⟨C,fun _ _ _ => uniform D p.le⟩
#print axioms existsClock
end
end GuardWalkProb
