import ForestDualLock
import ForestDualRightKey

namespace ForestDualRight
open ForestDualGate ForestDualPacking ForestGateFamily ForestGateUniversal
open StripGateDual StripGatePixel Finset GateTest FloorVisits Filter Classical
noncomputable section

def near (K : Finset ℕ) := K.biUnion fun r => Icc (r-2) (r+1)

theorem size (K : Finset ℕ) : (near K).card ≤ K.card * 4 := by
  apply card_biUnion_le.trans
  rw [← smul_eq_mul]
  apply sum_le_card_nsmul
  intro r _
  rw [Nat.card_Icc]
  omega

def linked (n p v : ℕ) :=
  ∃ h x r, InBlock h n ∧ x∈both h ∧ twin h (height n) (bits n) x p r ∧
    ∃ j, Landing (2^height n) (x+1) v j ∧ j≤6*h ∧ ¬Converges v

theorem locate {n p v : ℕ} (a : 2^128≤n) (e : linked n p v)
    {V : Finset ℕ} (m : v∈V) :
    p ∈ near (keys (bits n) (V ×ˢ range (6*(n+2)^6+1))) := by
  obtain ⟨h,x,r,u,s,t,j,b,_⟩ := e
  have z := (params a u).1
  have rkey := ForestDualRightKey.rightKey s z t (V:=V)
    (fun _ _ f => (ForestGateFiber.unique b f) ▸ m) ((n+2)^6) u.2
  have d := pinBoth s z t
  exact mem_biUnion.mpr ⟨r,rkey,mem_Icc.mpr (by omega)⟩

theorem support {n R : ℕ} (a : 2^128≤n) (b : Packed n R) :
    ∃ P V : Finset ℕ, P.card=R*(n+1) ∧ (∀ p∈P, ∃ v∈V, linked n p v) ∧
      (∀ v∈V, ∃ p∈P, linked n p v) ∧ R*(n+1) ≤ V.card*(6*(n+2)^6+1)*2*4 := by
  obtain ⟨f,g,h,d⟩ := b
  let P := (range R).biUnion g
  have sep : Set.PairwiseDisjoint (range R : Set ℕ) g :=
    fun i l j r e => (d i (mem_range.mp l) j (mem_range.mp r) e).2
  have sizes (i) (l : i∈range R) : (g i).card=n+1 := (h i (mem_range.mp l)).2.2.1
  have eq : P.card=R*(n+1) := by
    unfold P
    rw [card_biUnion sep,sum_congr rfl sizes,sum_const,card_range,smul_eq_mul]
  have get (p) (m : p∈P) : ∃ v, linked n p v := by
    obtain ⟨i,l,q⟩ := mem_biUnion.mp m
    obtain ⟨k,x,r,u,s,t⟩ := ForestDualLock.paired a (h i (mem_range.mp l)).2.2.2.1 q
    have t' := t
    obtain ⟨_,j,_,v,_,b,_,w,_,c,_⟩ := t'
    exact ⟨v,k,x,r,u,s,t,j,b,w,c⟩
  choose! v hv using get
  let V := P.image v
  refine ⟨P,V,eq,fun p m => ⟨v p,mem_image_of_mem _ m,hv p m⟩,?_,?_⟩
  · intro z l
    obtain ⟨p,m,rfl⟩ := mem_image.mp l
    exact ⟨p,m,hv p m⟩
  rw [← eq]
  let Z := V ×ˢ range (6*(n+2)^6+1)
  have sub : P ⊆ near (keys (bits n) Z) :=
    fun p m => locate a (hv p m) (mem_image_of_mem _ m)
  apply (card_le_card sub).trans
  apply (size _).trans
  apply Nat.mul_le_mul_right
  simpa only [Z,card_product,card_range] using keySize (bits n) Z

theorem forced (bad : ∃ x, 0<x ∧ ¬Converges x) :
    ∃ᶠ n in atTop, ∃ V : Finset ℕ, (∀ v∈V, ∃ p, linked n p v) ∧
      cap n ≤ V.card*(6*(n+2)^6+1)*2*4 := by
  apply ((ForestDualPacking.forced bad).and_eventually (eventually_ge_atTop (2^128))).mono
  rintro n ⟨b,a⟩
  obtain ⟨_,V,_,_,q,c⟩ := support a b
  exact ⟨V,fun v m => let ⟨p,_,l⟩ := q v m; ⟨p,l⟩,c⟩

end

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestDualRight.size, #[`Finset.card_biUnion_le,`Nat.card_Icc]),
      (`ForestDualRight.locate, #[`ForestDualRightKey.rightKey,`ForestGateFiber.unique,
        `StripGateDual.pinBoth,`ForestDualGate.params]),
      (`ForestDualRight.support, #[`ForestDualLock.paired,`ForestDualRight.locate,
        `ForestDualRight.size,`StripGatePixel.keySize,`Finset.card_biUnion]),
      (`ForestDualRight.forced, #[`ForestDualPacking.forced,`ForestDualRight.support])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end ForestDualRight
