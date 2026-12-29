import StripTriStamp
import ForestLateIntersect

namespace ForestLateTags
open GuardDualTable ForestBucketGrid Finset Classical
open StripTriStamp (radix tag)

def fee (n : ℕ) := (StripGateClock.gap ((n+2)^6)+2)*2*(n+1)
abbrev Code (n : ℕ) := Fin (n+1) → Fin (radix n) × Fin (radix n)

def code {n : ℕ} (D : Data n) : Code n := fun j =>
  (⟨D.z j%radix n,Nat.mod_lt _ (Nat.two_pow_pos _)⟩,
   ⟨D.v j%radix n,Nat.mod_lt _ (Nat.two_pow_pos _)⟩)

theorem trim {n : ℕ} {S : Finset ℕ} {D : ℕ → Data n} (g : Uniform S D) :
    ∃ U⊆S, Uniform U D ∧ (∀ i∈U,∀ k∈U,∀ j, tag (D i) j=tag (D k) j) ∧
      S.card ≤ U.card*2^fee n := by
  let V := fun c => S.filter (fun i => code (D i)=c)
  letI : Nonempty (Fin (radix n)) := ⟨⟨0,Nat.two_pow_pos _⟩⟩
  obtain ⟨c,_,b⟩ := exists_max_image univ (fun r => (V r).card) univ_nonempty
  have u : V c ⊆ S := filter_subset _ _
  refine ⟨V c,u,ForestLateIntersect.restrict g u,?_,?_⟩
  · intro i v k w j
    have e : code (D i) = code (D k) := (mem_filter.mp v).2.trans (mem_filter.mp w).2.symm
    have h := g.2.2 i (u v) k (u w) j j
    have a := congrArg (fun t : StripGateFixed.Color => t.1.1) h
    have d := congrArg (fun t : StripGateFixed.Color => t.2) h
    have r := congrArg (fun t : Code n => ((t j).1.val,(t j).2.val)) e
    exact Prod.ext a (Prod.ext d r)
  have sub : S ⊆ univ.biUnion V := fun i v => mem_biUnion.mpr ⟨_,mem_univ _,mem_filter.mpr ⟨v,rfl⟩⟩
  have z := (card_le_card sub).trans (card_biUnion_le.trans (sum_le_card_nsmul _ _ _ b))
  rw [card_univ,smul_eq_mul,mul_comm] at z
  apply z.trans_eq
  rw [Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,fee,pow_mul,pow_mul,pow_two]
  rfl

open Lean in
run_cmd do
  let n := `ForestLateTags.trim
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in #[`ForestLateIntersect.restrict, `StripTriStamp.tag, `Finset.exists_max_image,
      `Finset.card_biUnion_le, `Fintype.card_fun] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"
end ForestLateTags
