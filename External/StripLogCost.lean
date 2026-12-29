-- Lean 4.30.0-rc2. Fractional covers cost at most a polylogarithmic
-- multiple of their relative mass, apart from a summable error.
import StripClockCost
namespace StripLogCost
open StripClock StripNoise IslandPortTower StripClockCost IslandLadderLog
open Filter GateTest PortMatching CollatzGoal
noncomputable section

def weight (h : ℕ) := (h.log2+1)^2*((h.log2+1).sqrt+1)
def tariff (h : ℕ) (m : ℝ) := (weight h:ℝ)*m/(2:ℝ)^(7*step h)

theorem bound {h : ℕ} (a : Ready h) :
    (6*step h+2)*span h ≤ 1000000000*weight h*root h := by
  let q := h.log2+1
  let r := root h
  let b := q.sqrt+1
  have p : 1≤r := Nat.sqrt_le_sqrt
    (by have : 1≤step h := Nat.mul_pos (by decide : 0<32768) (Nat.succ_pos _)
        omega : 1≤depth h+step h)
  have m : h+1 ≤ (6*r)^2 := by
    have e : depth h+step h<(r+1)*(r+1) := Nat.lt_succ_sqrt _
    have s : h=depth h+8*step h := by have := a.1;unfold depth;omega
    have t : h+1≤8*((r+1)*(r+1)) := by omega
    apply t.trans
    nlinarith
  have f : ((h+1)*q).sqrt+1≤6*r*b := by
    have z : (h+1)*q < (6*r*b)^2 := by
      rw [mul_pow]
      exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left
        (by rw [pow_two];exact Nat.lt_succ_sqrt q : q<b^2) (by omega : 0<h+1))
        (Nat.mul_le_mul_right _ m)
    have z' := Nat.sqrt_le' ((h+1)*q)
    by_contra! l
    have := Nat.pow_le_pow_left (by omega : 6*r*b ≤ ((h+1)*q).sqrt) 2
    omega
  have i : 1≤q*(r*b) := Nat.mul_pos (by unfold q;omega)
    (Nat.mul_pos p (by unfold b;omega))
  have w : span h ≤ 3367*q*(r*b) := by
    have g := Nat.mul_le_mul_left (10*(8*q)*7) f
    change 10*(8*q*(7*(((h+1)*q).sqrt+1)))+7 ≤ _
    linarith only [g,i]
  have c : 6*step h+2≤200000*q := by unfold q step;omega
  apply (Nat.mul_le_mul c w).trans
  change _ ≤ 1000000000*(q^2*b)*r
  calc
    _ = 673400000*(q^2*b)*r := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))

theorem compare {h : ℕ} (a : Ready h) (m : ℝ) (v : 0≤m) :
    fee h m ≤ 1000000000*tariff h m := by
  have p : 1≤root h := Nat.sqrt_le_sqrt
    (by have : 1≤step h := Nat.mul_pos (by decide : 0<32768) (Nat.succ_pos _)
        omega : 1≤depth h+step h)
  have y : (0:ℝ)<root h := by exact_mod_cast p
  have w : (6*step h+2:ℝ)*span h ≤ 1000000000*weight h*(root h:ℝ) := by
    exact_mod_cast bound a
  unfold fee tariff
  rw [div_le_iff₀ y,← mul_div_assoc,div_mul_eq_mul_div,
      div_le_div_iff_of_pos_right (by positivity)]
  apply (mul_le_mul_of_nonneg_right w v).trans
  exact le_of_eq (by ring)

theorem amplify (m : ℕ → ℝ) (p : ∀ h, 0≤m h)
    (δ : ℝ) (g : ∀ᶠ H in atTop, δ ≤ ∑ h ∈ band H, fee h (m h)) :
    ∀ᶠ H in atTop, δ/1000000000 ≤ ∑ h ∈ band H, tariff h (m h) := by
  obtain ⟨N,f⟩ := eventually_atTop.mp ready
  filter_upwards [eventually_ge_atTop N,g] with H l e
  rw [div_le_iff₀ (by norm_num : (0:ℝ)<1000000000),mul_comm,Finset.mul_sum]
  apply e.trans
  apply Finset.sum_le_sum
  intro i s
  exact compare (f i (by have := Finset.mem_Ico.mp s;omega)) _ (p i)

theorem forced (bad : ∃ x, 0<x ∧ ¬Converges x) :
    ∃ ε : ℝ, 0<ε ∧ ∀ᶠ H in atTop, ∀ c : ∀ h, Cover h,
      ε ≤ ∑ h ∈ band H, tariff h (mass (c h)) := by
  obtain ⟨δ,p,g⟩ := StripClockCost.forced bad
  obtain ⟨N,f⟩ := eventually_atTop.mp ready
  refine ⟨δ/1000000000,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop N,g] with H l e c
  rw [div_le_iff₀ (by norm_num : (0:ℝ)<1000000000),mul_comm,Finset.mul_sum]
  apply (e c).trans
  apply Finset.sum_le_sum
  intro i s
  exact compare (f i (by have := Finset.mem_Ico.mp s;omega)) _
    (add_nonneg (Finset.sum_nonneg (fun j _ => (c i).pos j))
      (Finset.sum_nonneg (fun j _ => (c i).nonneg j)))

theorem matching (bad : ∃ x, 0<x ∧ ¬Converges x) :
    ∃ S : ℕ → Finset (ℕ × ℕ), (∀ h, Matching h (S h)) ∧
      ∃ ε : ℝ, 0<ε ∧ ∀ᶠ H in atTop, ε ≤
        ∑ h ∈ band H, tariff h (2*((S h).card:ℝ)) := by
  obtain ⟨S,w,δ,p,f⟩ := StripClockCost.matching bad
  exact ⟨S,w,δ/1000000000,by positivity,amplify (fun h => 2*((S h).card:ℝ)) (fun i => by positivity) _ f⟩

theorem enough (tiny : ∀ ε : ℝ, 0<ε → ∃ᶠ H in atTop, ∃ c : ∀ h, Cover h,
    (∑ h ∈ band H, tariff h (mass (c h))) < ε) : FinalBound := by
  apply CollatzGoal.criterion.mp
  intro x p
  by_contra e
  obtain ⟨ε,l,g⟩ := forced ⟨x,p,e⟩
  obtain ⟨H,⟨c,u⟩,v⟩ := ((tiny ε l).and_eventually g).exists
  exact (v c).not_gt u

#print axioms bound
#print axioms matching
#print axioms enough
end
end StripLogCost
