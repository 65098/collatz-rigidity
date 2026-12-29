import StripBucketJoint
import GuardDualShift

namespace ForestBucketCarry
open GuardDualTable GuardDualShift StripBucketJoint StripGateDual StripGateBridge Finset Classical
noncomputable section
variable {n : ℕ}

abbrev Code (n : ℕ) := Fin (n+1) → Fin 2 × Fin 3

def code (F : Data n) : Code n := fun j =>
  (⟨(green F j-hi F j)%2, Nat.mod_lt _ (by decide)⟩,
   ⟨(red F j-hi F j)%3, Nat.mod_lt _ (by decide)⟩)

theorem decode (a : 5000≤n) {F : Data n} (d : Ok F) (j : Fin (n+1)) :
    (code F j).1.val=green F j-hi F j ∧ (code F j).2.val=red F j-hi F j := by
  obtain ⟨b,g,f,h,m,r,c,s⟩ := d.2 j
  have u : hi F j≤green F j ∧ green F j≤hi F j+1 ∧ hi F j≤red F j ∧ red F j≤hi F j+2 :=
    pinBoth g (tune a b).1
      (show twin _ _ _ _ (green F j) (red F j) from ⟨_,_,_,_,f,h,m,r,c,s,rfl,rfl⟩)
  exact ⟨Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)⟩

theorem trim {S : Finset ℕ} {D : ℕ → Data n} (a : 5000≤n) (g : Ordered S D) :
    ∃ U⊆S, Ordered U D ∧ (∀ i∈U,∀ r∈U,∀ j k, color (D i) j k=color (D r) j k) ∧
      S.card ≤ U.card*2^(3*(n+1)) := by
  let V := fun c => S.filter (fun i => code (D i)=c)
  obtain ⟨c,_,b⟩ := exists_max_image univ (fun r => (V r).card) univ_nonempty
  have u : V c ⊆ S := filter_subset _ _
  have m := g.1.1
  refine ⟨V c,u,⟨⟨⟨fun i v => m.1 i (u v),fun i v k w => m.2.1 i (u v) k (u w),
    fun i v k w => m.2.2 i (u v) k (u w)⟩,fun i v k w => g.1.2 i (u v) k (u w)⟩,
    fun i v => g.2.1 i (u v),fun i v k w => g.2.2 i (u v) k (u w)⟩,?_,?_⟩
  · intro i v r w j k
    have e : code (D i) = code (D r) := (mem_filter.mp v).2.trans (mem_filter.mp w).2.symm
    have h (l) : timers (D i) l = timers (D r) l := by
      obtain ⟨_,t,y,p,q⟩ := m.2.1 i (u v) r (u w) l
      rw [timers,t,y,p,q];rfl
    rw [color,color,h j,h k,← (decode a (m.1 i (u v)) j).1,
      ← (decode a (m.1 i (u v)) k).2,e,(decode a (m.1 r (u w)) j).1,(decode a (m.1 r (u w)) k).2]
  have sub : S ⊆ univ.biUnion V := fun i v => mem_biUnion.mpr ⟨_,mem_univ _,mem_filter.mpr ⟨v,rfl⟩⟩
  have z := (card_le_card sub).trans (card_biUnion_le.trans (sum_le_card_nsmul _ _ _ b))
  rw [card_univ,smul_eq_mul,mul_comm] at z
  apply z.trans
  apply Nat.mul_le_mul_left
  rw [Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin,pow_mul]
  exact Nat.pow_le_pow_left (by decide) _

end

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestBucketCarry.decode, #[`StripGateDual.pinBoth,`StripGateBridge.tune]),
      (`ForestBucketCarry.trim, #[`ForestBucketCarry.decode,`Finset.exists_max_image,
        `Finset.card_biUnion_le,`Fintype.card_fun])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end ForestBucketCarry
