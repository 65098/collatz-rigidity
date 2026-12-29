import ForestDualRight

namespace ForestDualWitness
open StripGateDual ForestGateUniversal ForestGateFamily ForestDualGate ForestDualPacking
open Finset Classical FloorVisits Clock24 StripGatePixel ForestDualRight GateTest

def Witness (n : ℕ) (T E V : Finset ℕ) :=
    ∃ (y : ℕ) (I : Finset ℕ) (m z r v t : ℕ → ℕ), V=I.image v ∧ I.card=n+1 ∧ T=I.image z ∧
      E=I.image (tags n y m z) ∧ Set.InjOn (tags n y m z) (I:Set ℕ) ∧
      (∀ h∈I, InBlock h n ∧ prefixAt y h∈both h ∧
        Landing (2^height n) (prefixAt y h) (z h) (m h) ∧
        twin h (height n) (bits n) (prefixAt y h) (tags n y m z h) (r h) ∧
        Landing (2^height n) (prefixAt y h+1) (v h) (t h) ∧ t h≤6*h ∧ ¬Converges (v h) ∧
        r h=phase h (bits n) (v h) (t h) (odds (prefixAt y h+1) (t h))) ∧
      (∀ h∈I, prefixAt y h ∉ StripGateAvoid.loss StripGateCore.deleted h) ∧
      ∀ h∈I, ∀ k∈I, k<h → ∃ i≤1, ∃ j≤2, ∃ i'≤1, ∃ j'≤2,
        tags n y m z h-i=r h-j ∧ tags n y m z k-i'=r k-j' ∧
        (r h-j)%2^(bits n-(h-k))=(tags n y m z k-i')/2^(h-k)

theorem realize {n : ℕ} {T E : Finset ℕ} (a : 2^128≤n) (s : stamped n T E) :
    ∃ V : Finset ℕ, V.card ≤ n+1 ∧ Witness n T E V ∧ ∀ v∈V, ∃ p∈E, linked n p v := by
  obtain ⟨y,I,m,z,r,c,q,e,d,l,g⟩ := ForestDualLock.locked a s
  have get (h) (u : h∈I) : ∃ v t, Landing (2^height n) (prefixAt y h+1) v t ∧ t≤6*h ∧
      ¬Converges v ∧ r h=phase h (bits n) v t (odds (prefixAt y h+1) t) := by
    obtain ⟨_,t,_,v,_,b,_,w,_,k,_,f⟩ := (l h u).2.2.2
    exact ⟨v,t,b,w,k,f⟩
  choose! v t b using get
  refine ⟨I.image v,card_image_le.trans c.le,⟨y,I,m,z,r,v,t,rfl,c,q,e,d,?_,g⟩,?_⟩
  · intro h u
    obtain ⟨x,y',z',r'⟩ := l h u
    exact ⟨x,y',z',r',b h u⟩
  intro w hw
  obtain ⟨h,u,rfl⟩ := mem_image.mp hw
  obtain ⟨x,y',_,r'⟩ := l h u
  obtain ⟨f,j,k,_⟩ := b h u
  rw [e]
  exact ⟨_,mem_image_of_mem _ u,h,_,_,x,y',r',_,f,j,k⟩

theorem bound {n : ℕ} {T E V : Finset ℕ} (a : 2^128≤n) (w : Witness n T E V) :
    n+1≤V.card*(6*(n+2)^6+1)*2*4 := by
  obtain ⟨y,I,m,z,r,v,t,e,c,_,q,d,l,_⟩ := w
  have eq : E.card=n+1 := by rw [q,card_image_of_injOn d,c]
  let Z := V ×ˢ range (6*(n+2)^6+1)
  have sub : E ⊆ near (keys (bits n) Z) := by
    intro p hp
    rw [q] at hp
    obtain ⟨h,u,rfl⟩ := mem_image.mp hp
    obtain ⟨x,y',_,r',f,j,k,_⟩ := l h u
    exact locate a ⟨h,_,_,x,y',r',_,f,j,k⟩ (by rw [e];exact mem_image_of_mem _ u)
  rw [← eq]
  apply (card_le_card sub).trans
  apply (size _).trans
  apply Nat.mul_le_mul_right
  simpa only [Z,card_product,card_range] using keySize (bits n) Z

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestDualWitness.realize, #[`ForestDualLock.locked, `ForestDualWitness.Witness]),
      (`ForestDualWitness.bound, #[`ForestDualRight.locate, `ForestDualRight.size, `StripGatePixel.keySize])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end ForestDualWitness
