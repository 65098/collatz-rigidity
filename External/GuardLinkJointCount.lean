-- Lean 4.30.0-rc2. Two normalized correction residues lie in a cyclic band.
import GuardLinkJointLoss
namespace GuardLinkJointCount
open GuardDualTable GuardLinkFan GuardLinkSuffix GuardLinkRestart GuardLinkTwinKeys
open GuardLinkCollapse GuardLinkCohort GuardLinkCoupled GuardLinkJointLoss IslandPortRatioRelay
open ForestGateFamily CrossScale Clock24 OddCharge Finset Classical
noncomputable section
variable {n : ℕ} {F : Data n} {j r k : Fin (n+1)} {L R V E : Finset ℕ} {z : ℕ}
variable {D : ℕ → Port n} {i : ℕ → ℕ → ℕ}
def rad (n k : ℕ) := 16*2^(k-height n)
def band (q r : ℕ) : Finset (ℤ × ℤ) :=
  ((Ico 0 ((3:ℤ)^q)) ×ˢ (Icc (-(r:ℤ)) (r:ℤ))).image fun p => (p.1,(p.1+p.2)%3^q)
theorem size (q r : ℕ) : (band q r).card≤3^q*(2*r+1) := by
  apply card_image_le.trans
  rw [card_product,Int.card_Ico,Int.card_Icc,sub_zero]
  simp only [Int.toNat_pow_of_nonneg (by decide : (0:ℤ)≤3)]
  have E : ((r:ℤ)+1- -r).toNat=2*r+1 := by omega
  rw [E]
  rfl
theorem member {q r : ℕ} {x y : ℤ} (e : |x-y|≤r) : (x%3^q,y%3^q)∈band q r := by
  have p : (0:ℤ)<3^q := by positivity
  rw [abs_le] at e
  apply mem_image.mpr
  refine ⟨(x%3^q,y-x),mem_product.mpr ⟨mem_Ico.mpr ⟨Int.emod_nonneg _ p.ne',
    Int.emod_lt_of_pos _ p⟩,mem_Icc.mpr (by dsimp;omega)⟩,?_⟩
  dsimp
  rw [Int.emod_add_emod,show x+(y-x)=y by ring]
def digit (D : ℕ → Port n) (i u : ℕ → ℕ → ℕ) (v w q y c : ℕ) :=
  val D i u v w 0 y c%(3:ℤ)^q
theorem four (a : 2^128≤n) (d : Ok F)
    (h : ∀ v∈V, Chosen F j r k L R z v (D v))
    (s : ∀ y∈E, ∀ v∈V, i y v∈(D v).S ∧ low (D v) (i y v)=y)
    (sy : ∀ y∈E, ∀ c≤1, Sync (depth n (F.h k)) c D (i y) V) :
    ∃ u : ℕ → ℕ → ℕ,
      (∀ y∈E,∀ c≤1, u y c≤cap n ∧ ∀ v∈V,
        IslandRestart.First (depth n (F.h k)) (input D i y c v) (u y c)) ∧
      ∀ v∈V,∀ w∈V,∀ q,∀ y∈E,∀ y'∈E,
        digit D i u v w q y 0=digit D i u v w q y 1 ∧
        digit D i u v w q y' 0=digit D i u v w q y' 1 ∧
        (digit D i u v w q y 0,digit D i u v w q y' 0)∈band q (rad n (F.h k)) := by
  obtain ⟨u,t,o⟩ := joint a h s sy
  refine ⟨u,t,?_⟩
  intro v p w b q y e y' f
  have eq (x) (m : x∈E) (c) (l : c≤1) :
      digit D i u v w q x c=delta (D v) (D w) (i x v) (i x w)%3^q := by
    unfold digit GuardLinkJointLoss.val quotient
    rw [(o v p w b).1 x m c l,Nat.add_zero,Int.mul_ediv_cancel_left _ (by positivity)]
  rw [eq y e 0 (by decide),eq y e 1 (by decide),eq y' f 0 (by decide),eq y' f 1 (by decide)]
  refine ⟨rfl,rfl,member ?_⟩
  have A := s y e v p
  have B := s y e w b
  have C := s y' f v p
  have J := s y' f w b
  have H := coupled a (h v p) (h w b) A.1 B.1 C.1 J.1 (A.2.trans B.2.symm) (C.2.trans J.2.symm)
  have K := (d.2 k).1.1
  apply le_of_mul_le_mul_left _ (show (0:ℤ)<2^height n by positivity)
  unfold rad
  push_cast
  rw [←mul_assoc,mul_comm ((2:ℤ)^height n) 16,mul_assoc,←pow_add,
    Nat.add_sub_of_le (show height n≤F.h k by unfold height;omega)]
  exact H
#print axioms size
#print axioms four
end
end GuardLinkJointCount
