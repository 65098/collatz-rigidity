import C2Equivalence
import EndToEnd
namespace EndToEnd
open Classical Finset GateTest HeightGain LandingTotal LandingSupport PortResidualSum
open DensityLanding OddVisitLanding OddVisitHeavy Filter PortResidualSpan DensitySquare DensityDescent
theorem uniform :
    Standard ↔ ∀ N : ℕ, ∀ᶠ H : ℕ in atTop, ∀ c n : ℕ, n≤N →
      HeightOK c n H ∧ total c n H = 0 := by
  constructor
  · intro a N
    obtain ⟨J,_,safe⟩ := FluxHeight.finiteHeight (2^(2*(N*N)))
    let S := range (2*(N*N)+1)
    filter_upwards [eventually_ge_atTop J,
      eventually_ge_atTop (S.sup (fun s => 2^(6*bits s)))] with H g h
    intro c n l
    have u (s : ℕ) (m : s ∈ bands c n) : s ≤ 2*(N*N) :=
      (Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp m).1)).trans
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul l l))
    constructor
    · intro s m
      exact (le_sup (s:=S) (f:=fun s => 2^(6*bits s))
        (show s ∈ S from mem_range.mpr (Nat.lt_succ_of_le (u s m)))).trans h
    apply sum_eq_zero
    intro s m
    have e (b : ℕ) (r : b ∈ levels s) : unresolved b H = ∅ := by
      apply eq_empty_of_forall_notMem
      intro z w
      obtain ⟨v,f⟩ := mem_filter.mp w
      obtain ⟨q,t⟩ := mem_Icc.mp v
      have d := (mem_Icc.mp r).2.trans (u s m)
      exact f (monoHeight g (safe z (t.trans (Nat.pow_le_pow_right (by decide) d))
        (convert.mp a z ((Nat.two_pow_pos _).trans_le q))))
    unfold mean
    rw [sum_eq_zero,zero_div]
    intro b r
    simp [pairs,e b r]
  intro h
  apply convert.mpr
  apply C2Equivalence.total_iff.mp
  intro c L
  obtain ⟨H,g⟩ := (h (L+1)).exists
  obtain ⟨p,t⟩ := g c (L+1) le_rfl
  exact ⟨_,Nat.lt_succ_self L,H,p,by rw [t,mul_zero]; positivity⟩
#print axioms uniform
end EndToEnd
