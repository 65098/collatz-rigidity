import ForestBoundaryInterval
import StripGateClock

namespace ForestGateFiber
open StripGateClock StripLandingCell FloorVisits Clock24 ForestLiveRate Filter Finset Classical

theorem unique {L x z y t u : ℕ} (p : Landing L x z t) (q : Landing L x y u) : z=y := by
  have eq : t=u := by
    rcases lt_trichotomy t u with a|a|a
    · exact False.elim ((q.2.2 t a).not_ge (p.1.trans_le p.2.1))
    · exact a
    exact False.elim ((p.2.2 u a).not_ge (q.1.trans_le q.2.1))
  subst u
  exact p.1.symm.trans q.1

theorem oddCount (x n : ℕ) : odds x n≤n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => rw [odds]; omega

theorem bound : ∃ C : ℝ, 0≤C ∧ ∀ᶠ j : ℕ in atTop, ∀ {b : ℕ}, j/20≤b → b≤j/10 →
    ∀ (Z S : Finset ℕ), S⊆Good j → (∀ y∈S, ∃ z∈Z, ∃ t, Landing (2^b) y z t) →
    ((S.card:ℝ)/(livePool j).card)*2^(span j b) ≤ C*(6*j+1)*Z.card := by
  obtain ⟨C,c,g⟩ := ForestBoundaryInterval.bound
  refine ⟨2*C,by positivity,?_⟩
  filter_upwards [StripGateClock.large] with j h
  obtain ⟨l,r⟩ := h
  intro b a v Z S s p
  let w := span j b
  have hw : 1≤w ∧ 2*w≤j := by unfold w span; omega
  let I := Z ×ˢ range (6*j+1) ×ˢ ({1,2} : Finset ℕ)
  let F := fun i : ℕ × ℕ × ℕ =>
    S.filter (node j w i.1 i.2.1 (slot j i.1 i.2.1 i.2.2))
  have sub : S ⊆ I.biUnion F := by
    intro x hx
    obtain ⟨t,z,e,u,_,m⟩ := work l r a v (s hx)
    obtain ⟨y,hy,n,f⟩ := p x hx
    have hz : z∈Z := (unique e f).symm ▸ hy
    have o : odds x t∈range (6*j+1) := mem_range.mpr (Nat.lt_succ_of_le ((oddCount x t).trans u))
    have k : ∃ i∈({1,2}:Finset ℕ), slot j z (odds x t) i = t := by
      rcases clocks m hw.1 with h|h
      · exact ⟨1,by simp,h⟩
      exact ⟨2,by simp,h⟩
    obtain ⟨i,hi,eq⟩ := k
    exact mem_biUnion.mpr ⟨(z,odds x t,i),mem_product.mpr ⟨hz,mem_product.mpr ⟨o,hi⟩⟩,
      mem_filter.mpr ⟨hx,by simpa only [eq] using m⟩⟩
  have cost (i : ℕ × ℕ × ℕ) :
      ((F i).card:ℝ)/(livePool j).card*2^w ≤ C := by
    apply g ((filter_subset _ _).trans (s.trans ((filter_subset _ _).trans (filter_subset _ _)))) hw.2
    intro x hx y hy
    exact close (mem_filter.mp hx).2 (mem_filter.mp hy).2 (by omega)
  have h0 := (card_le_card sub).trans card_biUnion_le
  apply le_trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr h0) (by positivity : (0:ℝ)≤(livePool j).card)) (by positivity : (0:ℝ)≤2^w))
  rw [Nat.cast_sum,sum_div,sum_mul]
  apply (sum_le_card_nsmul _ _ C (fun i _ => cost i)).trans_eq
  simp [I,nsmul_eq_mul]
  ring

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestGateFiber.unique, #[`FloorVisits.Landing]),
      (`ForestGateFiber.oddCount, #[`Clock24.odds]),
      (`ForestGateFiber.bound, #[`ForestBoundaryInterval.bound,`StripLandingCell.close,
        `StripLandingCell.clocks,`StripGateClock.work,`ForestGateFiber.unique])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end ForestGateFiber
