import DensityDescent

namespace DensityFast
open Finset Classical PortResidualBand PortResidualSpan PortResidualSum
open PortResidualCriterion DensityDescent DensityRange DensitySquare
noncomputable section

def fast (d H s : ℕ) := layer d H s \ exceptional d H s

theorem hit {d H s y : ℕ} (p : y ∈ fast d H s) :
    ∃ i ≤ 5*bits s, CrossScale.run y i ≤ 2^(PortResidualDrop.stop (bits s)) := by
  obtain ⟨a,b⟩ := mem_sdiff.mp p
  have t : ¬ slow s y := fun e => b (mem_filter.mpr ⟨a,e⟩)
  unfold slow at t
  push Not at t
  exact t

def bill (c l r m H : ℕ) :=
  ∑ s ∈ keep c l r, (fast (min r (2*s+m)) H s).card * 3^(r-s)

variable {c l r m n : ℕ}
theorem split (q : 2*c*r ≤ m*m) (v : 2*n+m ≤ l) (H : ℕ) :
    n^4 * amount c l r m H ≤ n^4 * bill c l r m H + (r+1)*(6*3^r) := by
  have ca : (keep c l r).card ≤ r+1 :=
    (card_le_card (filter_subset ..)).trans (card_range _).le
  apply le_trans _ (Nat.add_le_add_left (Nat.mul_le_mul_right (6*3^r) ca) _)
  unfold amount bill
  rw [mul_sum,mul_sum,←smul_eq_mul (keep c l r).card,←sum_const,←sum_add_distrib]
  apply sum_le_sum
  intro s S
  obtain ⟨j,d,D,h⟩ := mem_filter.mp S
  have t := Nat.le_of_lt_succ (mem_range.mp j)
  have x := (mem_Icc.mp (centerRange h (mem_Icc.mp D).2 q)).2
  have y := (mem_Icc.mp D).1
  let z := min r (2*s+m)
  have w := (Nat.mul_le_mul_left (exceptional z H s).card
    (Nat.pow_le_pow_left (by omega : n ≤ s+1) 4)).trans (small z H s)
  have e : (layer z H s).card = (fast z H s).card + (exceptional z H s).card :=
    (card_sdiff_add_card_eq_card (show exceptional z H s ⊆ layer z H s from filter_subset ..)).symm
  change n^4 * ((layer z H s).card * 3^(r-s)) ≤ _
  rw [e,add_mul,mul_add]
  apply Nat.add_le_add_left
  rw [←mul_assoc,mul_comm (n^4)]
  apply (Nat.mul_le_mul_right _ w).trans
  rw [mul_assoc,←pow_add,Nat.add_sub_of_le t]

/-- One can discard all slow endpoints even after summing over the full square block. -/
theorem absorb {H : ℕ} (h : 4+2*c+36*D c ≤ n)
    (b : 2*D c * bill c (n*n) (2*(n*n)) (2*(c+1)*n) H ≤ n*3^(2*(n*n))) :
    K c*((2*(2*(c+1)*n)+1)*amount c (n*n) (2*(n*n)) (2*(c+1)*n) H) <
    (2*(n*n)+1-n*n)*3^(2*(n*n)) := by
  have q : 2*c*(2*(n*n)) ≤ 2*(c+1)*n*(2*(c+1)*n) := by
    nlinarith [Nat.zero_le (c*c*(n*n)), Nat.zero_le (c*(n*n))]
  have v : 2*n+2*(c+1)*n ≤ n*n := by nlinarith
  have pos : 0 < n := by omega
  have u := split q v H
  let P := 3^(2*(n*n))
  have er : 2*D c*((2*(n*n)+1)*6) ≤ n^4*n := by
    have w : 2*(n*n)+1 ≤ 3*(n*n) := by nlinarith
    have a := Nat.mul_le_mul (show 36*D c ≤ n by omega) (le_refl (n*n))
    have j : n^2 ≤ n^4 := Nat.pow_le_pow_right pos (by decide)
    nlinarith only [Nat.mul_le_mul_left (12*D c) w,a,Nat.mul_le_mul_right n j]
  have f : K c*(2*(2*(c+1)*n)+1) ≤ D c*n := by
    unfold D
    rw [mul_assoc (K c)]
    apply Nat.mul_le_mul_left
    nlinarith
  have bound : D c*amount c (n*n) (2*(n*n)) (2*(c+1)*n) H ≤ n*P := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2*n^4)
    unfold P
    linarith only [Nat.mul_le_mul_left (2*D c) u,Nat.mul_le_mul_left (n^4) b,
      Nat.mul_le_mul_right (3^(2*(n*n))) er]
  rw [←mul_assoc,show 2*(n*n)+1-n*n=n*n+1 by omega]
  apply lt_of_le_of_lt (Nat.mul_le_mul_right _ f)
  rw [mul_comm (D c),mul_assoc]
  apply lt_of_le_of_lt (Nat.mul_le_mul_left n bound)
  unfold P
  rw [←mul_assoc,add_mul,one_mul]
  exact Nat.lt_add_of_pos_right (by positivity)

theorem sufficient (s : ∀ c L : ℕ, ∃ n > L, ∃ H,
    2*D c * bill c (n*n) (2*(n*n)) (2*(c+1)*n) H ≤ n*3^(2*(n*n))) :
    DensityTargets.ZeroLower := by
  apply DensityRange.sufficient
  intro c L
  obtain ⟨n,t,H,b⟩ := s c (L+4+2*c+36*D c)
  exact ⟨n*n,2*(n*n),2*(c+1)*n,H,by nlinarith,
    by nlinarith [Nat.zero_le (c*c*(n*n)),Nat.zero_le (c*(n*n))],absorb (by omega) b⟩
#print axioms hit
#print axioms sufficient
end
end DensityFast
