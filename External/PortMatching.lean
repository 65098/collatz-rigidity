import IslandPortTower

namespace PortMatching
open IslandPortTower CrossScale

def Matching (h : ℕ) (S : Finset (ℕ × ℕ)) : Prop :=
  (∀ p ∈ S, RealEdge h p.1 p.2) ∧
  Set.InjOn Prod.fst (S : Set (ℕ × ℕ)) ∧ Set.InjOn Prod.snd (S : Set (ℕ × ℕ))

private def ports (h side : ℕ) :=
  ((Finset.range (2*2^h)) ×ˢ (Finset.range (6*h+1))).image
    (fun p => run (p.1+side) p.2)

private theorem finite {h y z : ℕ} (e : RealEdge h y z) :
    (y,z) ∈ ports h 0 ×ˢ ports h 1 := by
  obtain ⟨x,l,_,⟨i,u,_,_,_,a⟩,⟨j,v,_,_,_,b⟩,_⟩ := e
  exact Finset.mem_product.mpr
    ⟨Finset.mem_image.mpr ⟨(x,i),Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr l,Finset.mem_range.mpr (Nat.lt_succ_of_le u)⟩,a⟩,
     Finset.mem_image.mpr ⟨(x,j),Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr l,Finset.mem_range.mpr (Nat.lt_succ_of_le v)⟩,b⟩⟩

theorem maximum (h : ℕ) :
    ∃ S : Finset (ℕ × ℕ), Matching h S ∧ ∀ U, Matching h U → U.card ≤ S.card := by
  classical
  let A := (ports h 0 ×ˢ ports h 1).powerset.filter (Matching h)
  have mem (U) : U ∈ A ↔ Matching h U := by
    unfold A
    rw [Finset.mem_filter]
    refine ⟨And.right,fun m => ⟨Finset.mem_powerset.mpr ?_,m⟩⟩
    intro p q
    exact finite (m.1 p q)
  have e : ∅ ∈ A := (mem _).mpr (by simp [Matching])
  obtain ⟨S,t,w⟩ := Finset.exists_max_image A Finset.card ⟨_,e⟩
  exact ⟨S,(mem S).mp t,fun U u => w U ((mem U).mpr u)⟩

theorem endpoints {h : ℕ} {S : Finset (ℕ × ℕ)} (m : Matching h S)
    (best : ∀ U, Matching h U → U.card ≤ S.card) {y z : ℕ} (e : RealEdge h y z) :
    y ∈ S.image Prod.fst ∨ z ∈ S.image Prod.snd := by
  by_contra! no
  have a : (y,z) ∉ S := fun t => no.1 (Finset.mem_image.mpr ⟨_,t,rfl⟩)
  have b : Matching h (insert (y,z) S) := by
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

theorem existsMatching (h : ℕ) :
    ∃ S : Finset (ℕ × ℕ), Matching h S ∧ ∃ c : Cover h, mass c ≤ 2 * (S.card : ℝ) := by
  obtain ⟨S,m,b⟩ := maximum h
  let Y := S.image Prod.fst
  let Z := S.image Prod.snd
  let c : Cover h := {
    Y := Y, Z := Z
    w := fun y => if y ∈ Y then 1 else 0
    u := fun z => if z ∈ Z then 1 else 0
    pos := by intro i; split <;> norm_num
    nonneg := by intro i; split <;> norm_num
    hit := by
      intro y z e
      have t : y ∈ Y ∨ z ∈ Z := endpoints m b e
      by_cases a : y ∈ Y
      · by_cases d : z ∈ Z <;> norm_num [a,d]
      have d := t.resolve_left a
      norm_num [a,d] }
  refine ⟨S,m,c,?_⟩
  simp [mass,c,Y,Z,Finset.sum_ite_mem,Finset.card_image_iff.mpr m.2.1,
    Finset.card_image_iff.mpr m.2.2,two_mul]

open Lean in
run_cmd do
  for (n,deps) in #[
      (`PortMatching.maximum, #[``finite, `Finset.exists_max_image]),
      (`PortMatching.endpoints, #[`Set.injOn_insert, `Finset.card_insert_of_notMem]),
      (`PortMatching.existsMatching, #[`PortMatching.maximum, `PortMatching.endpoints,
        `IslandPortTower.Cover, `IslandPortTower.mass])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end PortMatching
