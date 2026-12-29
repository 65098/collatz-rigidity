import StripGateOverlap
import ForestDualPacking

namespace ForestDualLock
open StripGateDual ForestGateUniversal ForestGateFamily ForestDualGate ForestDualPacking
open Finset Classical FloorVisits Clock24 StripGatePixel

theorem width {n k h : ℕ} (a : 2^128≤n) (u : InBlock k n) (v : InBlock h n) :
    h-k ≤ bits n := by
  have l := Nat.pow_le_pow_left (show 200*(n+2)≤201*(n+1) by omega) 6
  rw [mul_pow,mul_pow] at l
  have x := u.1
  have y := v.2
  unfold bits IslandPortGateNormal.lower height extra
  omega

theorem right {n h x z m : ℕ} (a : 2^128≤n) (u : InBlock h n) (v : x∈both h)
    (l : Landing (2^height n) x z m) :
    ∃ r, twin h (height n) (bits n) x (phase h (bits n) z m (odds x m)) r := by
  obtain ⟨p,r,e⟩ := pair v (params a u).1
  obtain ⟨i,j,y,w,f,g,k⟩ := e
  obtain ⟨rfl,rfl⟩ := InverseExit.lowUnique f l
  exact ⟨r,i,j,y,w,f,g,k.1,k.2.1,k.2.2.1,k.2.2.2.1,rfl,k.2.2.2.2.2⟩

theorem paired {n p : ℕ} {T E : Finset ℕ} (a : 2^128≤n) (s : stamped n T E) (e : p∈E) :
    ∃ h x r, InBlock h n ∧ x∈both h ∧ twin h (height n) (bits n) x p r := by
  obtain ⟨y,I,m,z,_,_,rfl,_,b,_,g,_⟩ := s
  obtain ⟨h,v,rfl⟩ := mem_image.mp e
  obtain ⟨l,u,_,f,_⟩ := g h v
  obtain ⟨r,t⟩ := right a ⟨l,u⟩ (b h v) f
  exact ⟨h,_,r,⟨l,u⟩,b h v,t⟩

theorem locked {n : ℕ} {T E : Finset ℕ} (a : 2^128≤n) (s : stamped n T E) :
    ∃ (y : ℕ) (I : Finset ℕ) (m z r : ℕ → ℕ), I.card=n+1 ∧ T=I.image z ∧
      E=I.image (tags n y m z) ∧ Set.InjOn (tags n y m z) (I:Set ℕ) ∧
      (∀ h∈I, InBlock h n ∧ prefixAt y h∈both h ∧
        Landing (2^height n) (prefixAt y h) (z h) (m h) ∧
        twin h (height n) (bits n) (prefixAt y h) (tags n y m z h) (r h)) ∧
      (∀ h∈I, prefixAt y h ∉ StripGateAvoid.loss StripGateCore.deleted h) ∧
      ∀ h∈I, ∀ k∈I, k<h → ∃ i≤1, ∃ j≤2, ∃ i'≤1, ∃ j'≤2,
        tags n y m z h-i=r h-j ∧ tags n y m z k-i'=r k-j' ∧
        (r h-j)%2^(bits n-(h-k))=(tags n y m z k-i')/2^(h-k) := by
  obtain ⟨y,I,m,z,c,t,e,d,b,keep,g,_⟩ := s
  have u (h) (v : h∈I) : InBlock h n := ⟨(g h v).1,(g h v).2.1⟩
  have q (h) (v : h∈I) := right a (u h v) (b h v) (g h v).2.2.2.1
  choose! r f using q
  refine ⟨y,I,m,z,r,c,t,e,d,fun h v => ⟨u h v,b h v,(g h v).2.2.2.1,f h v⟩,keep,?_⟩
  intro h v k w l
  have eq : prefixAt (prefixAt y h) k = prefixAt y k :=
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega : k+1≤h+1))
  exact StripGateOverlap.lock l (width a (u k w) (u h v))
    (params a (u h v)).1 (params a (u k w)).1 (b h v) (by rw [eq]; exact b k w)
    (f h v) (by rw [eq]; exact f k w)

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestDualLock.width, #[`Nat.pow_le_pow_left]),
      (`ForestDualLock.right, #[`StripGateDual.pair, `InverseExit.lowUnique]),
      (`ForestDualLock.paired, #[`ForestDualLock.right, `ForestDualPacking.stamped]),
      (`ForestDualLock.locked, #[`ForestDualLock.right, `ForestDualLock.width, `StripGateOverlap.lock])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end ForestDualLock
