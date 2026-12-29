import ForestReturn
import DepthTree

namespace ForestRich
open ForestReturn GuardSourceTower GuardBloomCost Classical Filter
noncomputable section

def low (S : ℕ → Finset ℕ) (C : ℝ) (h : ℕ) :=
  (S h).filter fun x => ∀ H, volume S h x H ≤ C

theorem paid {S : ℕ → Finset ℕ} (fit : ∀ h, S h⊆Finset.range (2^(h+1)))
    {C : ℝ} (c : 0≤C) : Summable (mass (low S C)) := by
  apply summable_of_sum_range_le (c:=C) (fun _ => by unfold mass; positivity)
  apply ForestReturn.cap (fun h => (Finset.filter_subset _ _).trans (fit h)) c
  intro i x m H
  apply le_trans _ ((Finset.mem_filter.mp m).2 H)
  unfold volume
  apply Finset.sum_le_sum
  intro j _
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro y u
  obtain ⟨v,e⟩ := Finset.mem_filter.mp u
  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp v).1,e⟩

def rest (E : ℕ → Finset ℕ) (h : ℕ) := DepthPool.pool h \ E h

theorem restPaid (E : ℕ → Finset ℕ) {C : ℝ} (c : 0≤C) :
    Summable (mass (low (rest E) C)) :=
  paid (fun h => Finset.sdiff_subset.trans (fitsPool h)) c

theorem remove {S E : ℕ → Finset ℕ} (b : ¬Summable (mass S)) (s : Summable (mass E)) :
    ¬Summable (mass (fun h => S h \ E h)) := by
  intro p
  apply b
  apply Summable.of_nonneg_of_le (fun h => by unfold mass; positivity) _ (p.add s)
  intro h
  have sub : S h ⊆ (S h \ E h) ∪ E h := by
    intro x m
    simp [m]
  unfold mass
  rw [← add_div,← Nat.cast_add]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr
    ((Finset.card_le_card sub).trans (Finset.card_union_le _ _))) (by positivity)

def rich (E : ℕ → Finset ℕ) (C : ℝ) (h : ℕ) :=
  rest E h \ low (rest E) C h

theorem survives (bad : ∃ x, 0<x ∧ ¬GateTest.Converges x)
    (E : ℕ → Finset ℕ) (s : Summable (mass E)) {C : ℝ} (c : 0≤C) :
    ¬Summable (mass (rich E C)) :=
  remove (remove (DepthTree.survives bad) s) (restPaid E c)

theorem cutoff {E : ℕ → Finset ℕ} {C : ℝ} {h x : ℕ} (m : x ∈ rich E C h) :
    x ∈ rest E h ∧ ∃ H, C < volume (rest E) h x H := by
  obtain ⟨a,b⟩ := Finset.mem_sdiff.mp m
  refine ⟨a,?_⟩
  by_contra! f
  exact b (Finset.mem_filter.mpr ⟨a,f⟩)

theorem often (bad : ∃ x, 0<x ∧ ¬GateTest.Converges x)
    (E : ℕ → Finset ℕ) (s : Summable (mass E)) {C : ℝ} (c : 0≤C) :
    ∃ᶠ h in atTop, ∃ x ∈ rest E h, ∃ H, C < volume (rest E) h x H := by
  by_contra no
  apply survives bad E s c
  obtain ⟨N,g⟩ := eventually_atTop.mp (not_frequently.mp no)
  apply summable_of_ne_finset_zero (s:=Finset.range N)
  intro h u
  have e : rich E C h = ∅ := Finset.not_nonempty_iff_eq_empty.mp (by
    rintro ⟨x,m⟩
    exact g h (by simpa using u) ⟨x,cutoff m⟩)
  simp [mass,e]

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestRich.paid, #[`ForestReturn.cap, `summable_of_sum_range_le]),
      (`ForestRich.restPaid, #[`ForestRich.paid, `GuardBloomCost.fitsPool]),
      (`ForestRich.remove, #[`Finset.card_union_le]),
      (`ForestRich.survives, #[`DepthTree.survives, `ForestRich.restPaid, `ForestRich.remove]),
      (`ForestRich.cutoff, #[`ForestRich.rich, `ForestReturn.volume]),
      (`ForestRich.often, #[`ForestRich.survives, `ForestRich.cutoff])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end
end ForestRich
