-- Lean 4.30.0-rc2. One absolute coordinate, the others are relative. No independent ± factor.
import GuardLinkSharpBand
namespace GuardLinkVector
open GuardDualTable GuardLinkFan GuardLinkSuffix GuardLinkCollapse GuardLinkCoupled GuardLinkJointCount
open GuardLinkSharpBand ForestGateFamily Finset Classical
noncomputable section
variable {n : ℕ} {F : Data n} {j r k : Fin (n+1)} {L R V E : Finset ℕ} {z : ℕ}
variable {D : ℕ → Port n} {i : ℕ → ℕ → ℕ}
def X0 (D : ℕ → Port n) (i : ℕ → ℕ → ℕ) (v y : ℕ) : ℤ := raw (D v) (i y v)
def vec (E : Finset ℕ) (D : ℕ → Port n) (i : ℕ → ℕ → ℕ) (v : ℕ) (y : E) := X0 D i v y
def chip (r : ℕ) (x : ℤ) : Fin (r+1) :=
  ⟨(x%(r+1:ℤ)).toNat,by
    have h := Int.emod_lt_of_pos x (show 0<(r:ℤ)+1 by omega)
    omega⟩
theorem decode {r : ℕ} {x y : ℤ} (e : chip r x=chip r y) (a : |x-y|≤r) : x=y := by
  have m := congrArg Fin.val e
  change (x%(r+1:ℤ)).toNat=(y%(r+1:ℤ)).toNat at m
  have p : 0<(r:ℤ)+1 := by omega
  have b := Int.emod_nonneg x p.ne'
  have c := Int.emod_nonneg y p.ne'
  have g := Int.emod_add_mul_ediv x (r+1)
  have h := Int.emod_add_mul_ediv y (r+1)
  rw [abs_le] at a
  rcases lt_trichotomy (x/(r+1:ℤ)) (y/(r+1:ℤ)) with s|s|s
  · have u := mul_le_mul_of_nonneg_left (show x/(r+1:ℤ)+1≤y/(r+1:ℤ) by omega) p.le
    rw [mul_add,mul_one] at u
    omega
  · rw [s] at g;omega
  have u := mul_le_mul_of_nonneg_left (show y/(r+1:ℤ)+1≤x/(r+1:ℤ) by omega) p.le
  rw [mul_add,mul_one] at u
  omega
theorem widths (a : 2^128≤n) (l : F.h k<F.h r) (d : Ok F)
    (h : ∀ v∈V, Chosen F j r k L R z v (D v))
    (s : ∀ y∈E, ∀ v∈V, i y v∈(D v).S ∧ low (D v) (i y v)=y)
    {v w} (p : v∈V) (b : w∈V) {y} (e : y∈E) :
    |X0 D i v y-X0 D i w y|≤A n (F.h k) ∧ ∀ u∈E,
    |(X0 D i v u-X0 D i v y)-(X0 D i w u-X0 D i w y)|≤rad n (F.h k) := by
  have G := s y e v p
  have T := s y e w b
  have f := G.2.trans T.2.symm
  constructor
  · have X := short (by omega) l (h v p) (h w b) G.1 T.1 f
    have Y := short (by omega) l (h w b) (h v p) T.1 G.1 f.symm
    unfold X0 A
    rw [abs_le]
    omega
  intro u q
  have C := s u q v p
  have J := s u q w b
  have H := coupled a (h v p) (h w b) G.1 T.1 C.1 J.1 f (C.2.trans J.2.symm)
  have K := (d.2 k).1.1
  apply le_of_mul_le_mul_left _ (show (0:ℤ)<2^height n by positivity)
  unfold rad
  push_cast
  rw [←mul_assoc,mul_comm ((2:ℤ)^height n) 16,mul_assoc,←pow_add,
    Nat.add_sub_of_le (show height n≤F.h k by unfold height;omega)]
  unfold IslandPortRatioRelay.Tight delta at H
  unfold X0
  convert H using 3
  ring
theorem count (a : 2^128≤n) (l : F.h k<F.h r) (d : Ok F)
    (h : ∀ v∈V, Chosen F j r k L R z v (D v))
    (s : ∀ y∈E, ∀ v∈V, i y v∈(D v).S ∧ low (D v) (i y v)=y)
    (p : E.Nonempty) :
    (V.image (vec E D i)).card ≤ (A n (F.h k)+1)*(rad n (F.h k)+1)^(E.card-1) := by
  obtain ⟨y,e⟩ := p
  let Y : E := ⟨y,e⟩
  let T := Fin (A n (F.h k)+1) × (↥(E.erase y) → Fin (rad n (F.h k)+1))
  let f : (↥E → ℤ) → T := fun g =>
    (chip _ (g Y),fun u => chip _ (g ⟨u,(mem_erase.mp u.2).2⟩-g Y))
  have c : (univ : Finset T).card=(A n (F.h k)+1)*(rad n (F.h k)+1)^(E.card-1) := by
    simp [T,card_erase_of_mem e]
  rw [←c]
  apply card_le_card_of_injOn f (fun _ _ => mem_univ _)
  intro x b z q r0
  obtain ⟨v,t,rfl⟩ := mem_image.mp b
  obtain ⟨w,u,rfl⟩ := mem_image.mp q
  have H := widths a l d h s t u e
  have X := decode (congrArg Prod.fst r0) H.1
  funext j0
  by_cases g : j0.val=y
  · rw [show j0=Y by exact Subtype.ext g];exact X
  let U : ↥(E.erase y) := ⟨j0.val,mem_erase.mpr ⟨g,j0.2⟩⟩
  have P := decode (congrFun (congrArg Prod.snd r0) U) (H.2 j0 j0.2)
  exact sub_left_inj.mp (P.trans (by rw [X]))
#print axioms count
end
end GuardLinkVector
