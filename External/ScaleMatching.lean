import GuardClockThin

namespace ScaleMatching
open GuardClockThin GuardClockReuse

section Relation
variable {α β : Type*}

def Independent (E : α → β → Prop) (S : Finset (α × β)) : Prop :=
  (∀ p ∈ S, E p.1 p.2) ∧
  Set.InjOn Prod.fst (S : Set (α × β)) ∧ Set.InjOn Prod.snd (S : Set (α × β))

theorem maximum (E : α → β → Prop) (B : Finset (α × β))
    (bounded : ∀ y z, E y z → (y,z) ∈ B) :
    ∃ S : Finset (α × β), Independent E S ∧ ∀ U, Independent E U → U.card ≤ S.card := by
  classical
  let A := B.powerset.filter (Independent E)
  have mem (U) : U ∈ A ↔ Independent E U := by
    unfold A
    rw [Finset.mem_filter]
    refine ⟨And.right,fun m => ⟨Finset.mem_powerset.mpr ?_,m⟩⟩
    intro p q
    exact bounded _ _ (m.1 p q)
  have e : ∅ ∈ A := (mem _).mpr (by simp [Independent])
  obtain ⟨S,t,w⟩ := Finset.exists_max_image A Finset.card ⟨_,e⟩
  exact ⟨S,(mem S).mp t,fun U u => w U ((mem U).mpr u)⟩

theorem endpoints [DecidableEq α] [DecidableEq β] {E : α → β → Prop} {S : Finset (α × β)} (m : Independent E S)
    (best : ∀ U, Independent E U → U.card ≤ S.card) {y : α} {z : β} (e : E y z) :
    y ∈ S.image Prod.fst ∨ z ∈ S.image Prod.snd := by
  by_contra! no
  have a : (y,z) ∉ S := fun t => no.1 (Finset.mem_image.mpr ⟨_,t,rfl⟩)
  have b : Independent E (insert (y,z) S) := by
    refine ⟨?_,?_,?_⟩
    · intro p q
      rcases Finset.mem_insert.mp q with rfl|r
      · exact e
      exact m.1 p r
    · rw [Finset.coe_insert,Set.injOn_insert (show (y,z) ∉ (S : Set _) from a),
        ← Finset.coe_image]
      exact ⟨m.2.1,no.1⟩
    · rw [Finset.coe_insert,Set.injOn_insert (show (y,z) ∉ (S : Set _) from a),
        ← Finset.coe_image]
      exact ⟨m.2.2,no.2⟩
  have w := best _ b
  rw [Finset.card_insert_of_notMem a] at w
  omega

end Relation

def Matching (h n : ℕ) (S : Finset (ℕ × ℕ)) : Prop := Independent (ThinEdge h n) S

theorem existsMatching {h n : ℕ} (f : Fits h n) :
    ∃ S : Finset (ℕ × ℕ), Matching h n S ∧ ∃ c : Plan h n, size c ≤ 2 * (S.card : ℝ) := by
  let V := Finset.range (2^(n+2))
  have bounded (y z : ℕ) (e : ThinEdge h n y z) : (y,z) ∈ V ×ˢ V := by
    obtain ⟨x,l,k,p⟩ := e
    obtain ⟨a,b⟩ := location f (y:=y) (z:=z) ⟨x,l,k.1,p⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr a.2,Finset.mem_range.mpr b.2⟩
  obtain ⟨S,m,b⟩ := maximum (ThinEdge h n) _ bounded
  let Y := S.image Prod.fst
  let Z := S.image Prod.snd
  let c : Plan h n := {
    Y := Y, Z := Z
    w := fun y => if y ∈ Y then 1 else 0
    u := fun z => if z ∈ Z then 1 else 0
    pos := by intro i; split <;> norm_num
    nn := by intro i; split <;> norm_num
    hit := by
      intro y z e
      have t : y ∈ Y ∨ z ∈ Z := endpoints m b e
      by_cases a : y ∈ Y
      · by_cases d : z ∈ Z <;> norm_num [a,d]
      have d := t.resolve_left a
      norm_num [a,d] }
  refine ⟨S,m,c,?_⟩
  simp [size,c,Y,Z,Finset.sum_ite_mem,Finset.card_image_iff.mpr m.2.1,
    Finset.card_image_iff.mpr m.2.2,two_mul]

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ScaleMatching.maximum, #[`ScaleMatching.Independent, `Finset.exists_max_image]),
      (`ScaleMatching.endpoints, #[`Set.injOn_insert, `Finset.card_insert_of_notMem]),
      (`ScaleMatching.existsMatching, #[`ScaleMatching.maximum, `ScaleMatching.endpoints,
        `GuardClockReuse.location, `GuardClockThin.Plan, `GuardClockThin.size])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end ScaleMatching
