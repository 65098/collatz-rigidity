-- Lean 4.30.0-rc2. For repeated non-designated middle landings.
import IslandPortRatioWords
import GuardLinkDelta
namespace IslandPortRatioFan
open IslandPortRatioFour IslandPortRatioWords GuardDualTable GuardLinkRect
open GuardLinkFan GuardLinkSuffix GuardLinkPivot StripTriGraph StripTriStamp
open Finset Classical
noncomputable section
variable {n : ℕ} {F : Data n} {j r k : Fin (n+1)} {L R : Finset ℕ} {z : ℕ}
def late (P : Port n) (x u : ℕ) := word (P.D x) P.b u
def bit (P : Port n) (x : ℕ) := side (P.D x) P.b P.c

theorem two {P Q : Port n} {v v' i y u : ℕ} (a : 5000≤n) (l : F.h k<F.h r)
    (g : Chosen F j r k L R z v P) (f : Chosen F j r k L R z v' Q)
    (t : i∈P.S) (s : y∈Q.S) (e : mid P i=mid Q y) (b : u≤cut n)
    (p : late P i u=late Q y u) (q : bit P i=bit Q y) :
    low P i=low Q y := by
  obtain ⟨A,K,M,T,U⟩ := labels g t
  obtain ⟨B,J,N,V,W⟩ := labels f s
  have H := (recoverEq a A B (M.trans N.symm) (U.trans W.symm)).mp (.inl e)
  have c : code (P.D i) P.b P.b P.c=code (Q.D y) Q.b Q.b Q.c := by
    unfold code;rw [H,U.trans W.symm,T.trans V.symm]
  let S : Finset ℕ := {mid P i,mid Q y}
  let Z : Finset ℕ := {low P i,low Q y}
  have h1 : Witness (P.D i) P.b P.b P.c S Z (P.D i) P.b P.b P.c :=
    ⟨A,rfl,rfl,rfl,rfl,by simp [S,mid],by simp [Z,low]⟩
  have h2 : Witness (P.D i) P.b P.b P.c S Z (Q.D y) Q.b Q.b Q.c :=
    ⟨B,N.trans M.symm,N.trans M.symm,J.trans K.symm,c.symm,by simp [S,mid],by simp [Z,low]⟩
  exact IslandPortRatioWords.decode a (by omega) h1 h2 e b p q

theorem bound {V : Finset ℕ} {D : ℕ → Port n} {i : ℕ → ℕ} {y u : ℕ}
    (a : 5000≤n) (l : F.h k<F.h r) (b : u≤cut n)
    (h : ∀ v∈V, Chosen F j r k L R z v (D v))
    (t : ∀ v∈V, i v∈(D v).S ∧ mid (D v) (i v)=y) :
    let A := fun v => shift (F.h r-F.h k) (D v) (i v)
    let B := fun v => late (D v) (i v) u
    V.card≤(V.image A).card*((V.image B).card*2) := by
  intro A B
  rw [← card_range 2,← card_product,← card_product]
  apply card_le_card_of_injOn (fun v => (A v,B v,bit (D v) (i v)))
  · exact fun v e => mem_product.mpr ⟨mem_image_of_mem _ e,
      mem_product.mpr ⟨mem_image_of_mem _ e,mem_range.mpr (Nat.mod_lt _ (by decide))⟩⟩
  intro v e w m c
  obtain ⟨r0,c0⟩ := Prod.mk.inj c
  obtain ⟨s0,d0⟩ := Prod.mk.inj c0
  have g := (t v e).2.trans (t w m).2.symm
  exact (GuardLinkSuffix.decode a l (h v e) (h w m) (t v e).1 (t w m).1 g r0).mp
    (two a l (h v e) (h w m) (t v e).1 (t w m).1 g b s0 d0)
#print axioms bound
end
end IslandPortRatioFan
