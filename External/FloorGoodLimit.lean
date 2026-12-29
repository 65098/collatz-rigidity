import EventualMinimum

/-! Transfer harmonic lower bounds to permanent minimum mass by summing
dyadic shell frequencies. The fixed initial Cesàro error is absorbed by n. -/
namespace FloorGoodLimit
open scoped Classical
open Finset Filter Topology FloorAtomTail FloorLaw Q3ShellCount
variable {b H : ℕ} {r : ℝ} {A : Finset ℕ}

theorem shells (p : ∀ x ∈ A, 0<x ∧ x<2^H ∧ minimum x=b) :
    (∑ x ∈ A, 1/(x:ℝ)) ≤ ∑ h ∈ range H, freq (fun x => minimum x=b) h := by
  have m : Set.MapsTo Nat.log2 A (range H) := fun x hx =>
    mem_range.mpr ((Nat.log2_lt (p x hx).1.ne').mpr (p x hx).2.1)
  rw [←sum_fiberwise_of_maps_to m]
  apply sum_le_sum
  intro h _
  let U := A.filter fun x => x.log2=h
  let P := fun x => minimum x=b
  letI : DecidablePred P := fun x => Classical.propDecidable (P x)
  have q : U ⊆ (box h).filter P := by
    intro x hx
    obtain ⟨i,e⟩ := mem_filter.mp hx
    rw [←e]
    exact mem_filter.mpr ⟨mem_Ico.mpr
      ⟨Nat.log2_self_le (p x i).1.ne',Nat.lt_log2_self⟩,(p x i).2.2⟩
  apply le_trans (b:=∑ _x ∈ U, (1:ℝ)/2^h)
  · apply sum_le_sum
    intro x hx
    exact one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast (mem_Ico.mp (mem_filter.mp (q hx)).1).1)
  rw [sum_const,nsmul_eq_mul,←mul_div_assoc,mul_one]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card q)) (by positivity)

theorem bound (h : ∀ᶠ n : ℕ in atTop, ∃ A : Finset ℕ,
    (∀ x ∈ A, 0<x ∧ x<2^(11*(8*n+500)) ∧ minimum x=b) ∧
    (n:ℝ)*r ≤ ∑ x ∈ A, 1/(x:ℝ)) : r ≤ 88 * EventualMinimum.mass b := by
  by_contra! e
  obtain ⟨d,p,q⟩ := exists_between (show EventualMinimum.mass b < r/88 by linarith)
  let f := freq (fun x => minimum x=b)
  obtain ⟨K,t⟩ := eventually_atTop.mp ((EventualMinimum.point b).eventually (gt_mem_nhds p))
  let C := ∑ j ∈ range K, f j
  have z : 0 ≤ d := (EventualMinimum.positive b).trans p.le
  have u : 0 < r - 88*d := by linarith
  obtain ⟨n,⟨A,a,m⟩,s,v⟩ := (h.and ((eventually_ge_atTop K).and
    (tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop
      ((C+5500*d)/(r-88*d)))))).exists
  have l := (div_lt_iff₀ u).mp v
  let M := 11*(8*n+500)
  have w : K ≤ M := by unfold M; omega
  have g : (n:ℝ)*r ≤ ∑ j ∈ range M, f j := m.trans (shells a)
  rw [←sum_range_add_sum_Ico f w] at g
  have y : (∑ j ∈ Ico K M, f j) ≤ M*d := by
    apply le_trans (b:=∑ _j ∈ Ico K M, d)
    · exact sum_le_sum fun j hj => (t j (mem_Ico.mp hj).1).le
    rw [sum_const,nsmul_eq_mul,Nat.card_Ico]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le ..)) z
  have v : (n:ℝ)*r ≤ C + M*d := g.trans (add_le_add_right y _)
  unfold M at v
  push_cast at v
  linarith only [l,v]

#print axioms shells
#print axioms bound
end FloorGoodLimit
