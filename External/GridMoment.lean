import GridVisit
namespace GridMoment
open Finset GridColumn GridAverage GridSpread GridVisit GateTest
noncomputable section

theorem pair (q w x y : ℕ) (p : q*x ≤ w) :
    2*w*(w-q*x) + 2*w*(q*y) ≤ q^2*squareGap x y + 4*w*w := by
  unfold squareGap
  rcases le_total x y with l|l
  · rw [Nat.sub_eq_zero_of_le l]
    zify [p,l]
    nlinarith [sq_nonneg ((q:ℤ)*(y-x)-w)]
  · rw [Nat.sub_eq_zero_of_le l]
    zify [p,l]
    nlinarith [sq_nonneg ((q:ℤ)*(y-x)-w)]

theorem one (q w N x : ℕ) (f : ℕ → ℕ) (h : 2*(N*w) ≤ q*∑ i ∈ range N, f i) :
    2*(N*w)*(w-q*x) ≤ q^2*∑ i ∈ range N, squareGap x (f i) := by
  by_cases p : q*x ≤ w
  · have g := sum_le_sum (s:=range N) fun i _ => pair q w x (f i) p
    rw [sum_add_distrib,sum_add_distrib,sum_const,sum_const,card_range,smul_eq_mul,
      smul_eq_mul,←mul_sum,←mul_sum,←mul_sum] at g
    linarith only [g,Nat.mul_le_mul_left (2*w) h]
  · rw [Nat.sub_eq_zero_of_le (by omega : w ≤ q*x),mul_zero]
    exact Nat.zero_le _

def samples (m J r N i : ℕ) := hits m J r (N+i)

theorem estimate {m J q r N : ℕ}
    (h : 2*(N*W r) ≤ q*∑ i ∈ range N, samples m J r N i) :
    2*(N*W r)*deficit m J q r N ≤ q^2*spread N (samples m J r N) := by
  unfold spread deficit shortfall
  rw [mul_sum,mul_sum]
  exact sum_le_sum fun i _ => one q (W r) N (samples m J r N i) _ h

theorem necessary (bad : ∃ x, 0<x ∧ ¬Converges x) :
    ∃ d L : ℕ, 0<d ∧ ∀ m J q B r N : ℕ, checked m → 0<q → 6152*d*q ≤ B →
      L ≤ r → L ≤ N → size (B*r) ≤ N →
      2*(N*W r) ≤ q*∑ i ∈ range N, samples m J r N i →
      (N*W r)^2 ≤ d*q^2*spread N (samples m J r N) := by
  obtain ⟨d,L,p,g⟩ := GridVisit.necessary bad
  refine ⟨d,L,p,?_⟩
  intro m J q B r N c j b a w l h
  linarith only [Nat.mul_le_mul_left (N*W r) (g m J q B r N c j b a w l),
    Nat.mul_le_mul_left d (estimate h)]

theorem sufficient (small : ∀ d L : ℕ, 0<d → ∃ m J q B r N : ℕ, checked m ∧ 0<q ∧
    6152*d*q ≤ B ∧ L ≤ r ∧ L ≤ N ∧ size (B*r) ≤ N ∧
    2*(N*W r) ≤ q*∑ i ∈ range N, samples m J r N i ∧
    d*q^2*spread N (samples m J r N) < (N*W r)^2) :
    ∀ x, 0<x → Converges x := by
  intro x h
  by_contra f
  obtain ⟨d,L,p,v⟩ := necessary ⟨x,h,f⟩
  obtain ⟨m,J,q,B,r,N,c,j,b,a,w,l,t,g⟩ := small d L p
  exact g.not_ge (v m J q B r N c j b a w l t)
#print axioms sufficient
end
end GridMoment
