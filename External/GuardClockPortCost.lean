-- Lean 4.30.0-rc2. Combine IslandPortJoint.weighted with the same real edges.
import IslandPortJoint
import GuardClockMeshCut
import MeshPort
namespace GuardClockPortCost
open GuardClockBands GuardClockMeshCut StripMesh GateTest Filter Classical
open IslandPortJoint IslandLadderLog GuardRunStack PrimitiveRoots WordCover OrbitWindows
noncomputable section

def realEdge (h x : ℕ) := (2^h≤x ∧ Boundary x) ∧ ¬PortPair.exceptional h x

def Covers (h k d m : ℕ) (F : ℝ) :=
  ∃ (w u : ℕ → ℝ) (Y Z : Finset ℕ), (∀ i, 0≤w i) ∧ (∀ i, 0≤u i) ∧
    (∑ y ∈ Y, w y)+(∑ z ∈ Z, u z) ≤ (2:ℝ)^(7*k)*F ∧
    ∀ x<2*2^h, realEdge h x → ∀ y z, IslandPortJoint.Pair h k d (m^2) x y z →
      (0<w y → y∈Y) ∧ (0<u z → z∈Z) ∧ 1≤w y+u z

def bill (h k m : ℕ) (F : ℝ) := (6*k+2:ℝ)*(6*h+1:ℝ)*F/m

theorem priced : ∃ C : ℝ, 0≤C ∧ ∀ h d m : ℕ, ∀ F : ℝ,
    h=d+8*step h → 6*h≤2^step h → 1≤m → m^2≤d+step h →
    Covers h (step h) d m F → rate realEdge h ≤ C*bill h (step h) m F := by
  obtain ⟨C,p,w⟩ := IslandPortCharge.price
  refine ⟨C,p,fun h d m F a b l r cv => ?_⟩
  have t : 0<step h := Nat.mul_pos (by decide : 0<32768) (Nat.succ_pos _)
  generalize eq : step h=k at *
  have e := a
  obtain ⟨f,g,Y,Z,j,o,s,c⟩ := cv
  let A := (∑ y ∈ Y, f y)+(∑ z ∈ Z, g z)
  have nn : 0≤A := add_nonneg (Finset.sum_nonneg fun _ _ => j _)
    (Finset.sum_nonneg fun _ _ => o _)
  have v := weighted (by omega : d+7*k≤h) t b r (2*2^h) (realEdge h) f g j o Y Z
    (fun x u z => by
      obtain ⟨y,b',q⟩ := IslandPortJoint.pair (m^2) e.ge t
        (fun g => z.2 (.inl (by unfold badAt;rw [eq];exact g))) (fun g => z.2 (.inr (by unfold badAt;rw [eq];exact g))) z.1.2
      exact ⟨y,b',q,c x u z y b' q⟩)
  clear eq
  have q := mul_le_mul_of_nonneg_left v (Nat.cast_nonneg (α:=ℝ) m)
  have z := mul_le_mul_of_nonneg_right (w k d m l r)
    (mul_nonneg (by positivity : (0:ℝ)≤6*h+1) nn)
  have y := mul_le_mul_of_nonneg_left s
    (by positivity : (0:ℝ)≤C*(6*k+2:ℝ)*2^(d+k)*(6*h+1:ℝ))
  change _ ≤ _ * ((2:ℝ)^(7*k)*F) at y
  rw [show C*(6*k+2:ℝ)*2^(d+k)*(6*h+1:ℝ)*((2:ℝ)^(7*k)*F)=
    C*(6*k+2:ℝ)*(6*h+1:ℝ)*F*2^h by
      rw [show (2:ℝ)^h=2^(d+k)*2^(7*k) by rw [← pow_add, show d+k+7*k=h by omega]];ring] at y
  have mp : (0:ℝ)<m := by exact_mod_cast l
  unfold rate bill
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) mp]
  change _ ≤ C*((6*k+2:ℝ)*(6*h+1:ℝ)*F)*2^h
  change (m:ℝ)*_ ≤ (m:ℝ)*(_*(6*h+1:ℝ)*A) at q
  change _ * A ≤ _ at y
  linarith only [q,z,y]

#print axioms priced
end
end GuardClockPortCost
