import OddVisitBlock

namespace OddVisitHeavy
open Finset Classical PortResidualSum OddVisitBlock OddVisitCenter
noncomputable section
variable {n c : ℕ}

def E (c : ℕ) := K c * (4*(c+1)+1)
def clock (c n : ℕ) := 2*(c+1)*n
def bands (c n : ℕ) := keep c (n*n) (2*(n*n))
def heavy (c n H : ℕ) := (bands c n).filter fun s =>
  1 ≤ 6*(E c:ℝ)*n*pool (2*(n*n)) (clock c n) H s

theorem frequent (p : 1 ≤ n) (H : ℕ)
    (h : ∀ d ∈ Icc (n*n) (2*(n*n)), 0 < d ∧ 2^d ≤ c * FoldShell.sum FoldShell.live (2^d) (2^d)) :
    n*n < 16*c*(heavy c n H).card := by
  let R := 2*(n*n)
  let m := clock c n
  let F := heavy c n H
  let S := bands c n \ F
  have q : 2*c*R ≤ m*m := by
    unfold R m clock
    nlinarith [Nat.zero_le (c*c*(n*n)),Nat.zero_le (c*(n*n))]
  have l := lower F q H h
  have eq : (Icc (n*n) R).card = n*n+1 := by rw [Nat.card_Icc];unfold R;omega
  change ((Icc (n*n) R).card:ℝ) ≤ 8*c*F.card +
      K c * (2*(m:ℝ)+1) * ∑ s ∈ S, pool R m H s at l
  rw [eq] at l
  push_cast at l
  have f : K c*(2*m+1) ≤ E c*n := by
    unfold E
    rw [mul_assoc (K c)]
    apply Nat.mul_le_mul_left
    unfold m clock
    nlinarith
  have one (s) (a : s ∈ S) :
      6*(K c:ℝ)*(2*m+1)*pool R m H s ≤ 1 := by
    obtain ⟨j,k⟩ := mem_sdiff.mp a
    have w : 6*(E c:ℝ)*n*pool R m H s < 1 :=
      lt_of_not_ge fun g => k (mem_filter.mpr ⟨j,g⟩)
    apply le_trans _ w.le
    apply mul_le_mul_of_nonneg_right _ (by unfold pool; positivity)
    rw [mul_assoc 6,mul_assoc 6]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast f) (by norm_num)
  have b := sum_le_sum one
  rw [←mul_sum,sum_const,nsmul_eq_mul,mul_one] at b
  have sc : S.card ≤ 2*(n*n)+1 :=
    (card_le_card (sdiff_subset.trans (filter_subset ..))).trans (card_range _).le
  by_contra! a
  have v : 16*(c:ℝ)*F.card ≤ n*n := by exact_mod_cast a
  have w : (S.card:ℝ) ≤ 2*((n:ℝ)*n)+1 := by exact_mod_cast sc
  linarith only [l,v,w,b,show 0 ≤ (n:ℝ)*n by positivity]

theorem necessary (bad : ∃ x, 0 < x ∧ ¬GateTest.Converges x) :
    ∃ c L : ℕ, ∀ n > L, ∀ H, n*n < 16*c*(heavy c n H).card := by
  obtain ⟨c,L,h⟩ := CollatzDensity.shellDensity bad
  refine ⟨c,L,?_⟩
  intro n N H
  apply frequent (by omega) H
  intro d D
  have j := (mem_Icc.mp D).1
  have k : n ≤ d := by nlinarith
  have : d < 2^d := Nat.lt_two_pow_self
  exact ⟨by omega,h _ (by omega)⟩

theorem sufficient (test : ∀ c L : ℕ, ∃ n > L, ∃ H,
    16*c*(heavy c n H).card ≤ n*n) : DensityTargets.ZeroLower := by
  apply DensityTargets.criterion.mpr
  intro x h
  by_contra e
  obtain ⟨c,L,f⟩ := necessary ⟨x,h,e⟩
  obtain ⟨n,N,H,b⟩ := test c L
  exact (f n N H).not_ge b
#print axioms sufficient
end
end OddVisitHeavy
