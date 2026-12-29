-- Lean 4.30.0-rc2. Charge one offset per table, then a strict low-scale interval per point.
import GuardLinkLevelLock
namespace GuardLinkFullCount
open GuardDualTable GuardLinkFan GuardLinkSuffix GuardLinkRestart GuardLinkCollapse GuardLinkVector
open GuardLinkSharpBand GuardLinkJointCount GuardLinkVectorScale GuardLinkLevelLock
open ForestGateFamily Finset Classical
noncomputable section
variable {n : ℕ} {F : Data n} {j r k : Fin (n+1)} {L R V E : Finset ℕ} {z : ℕ}
variable {D : ℕ → Port n} {i : ℕ → ℕ → ℕ}
def data (E : Finset ℕ) (D : ℕ → Port n) (i : ℕ → ℕ → ℕ) (v : ℕ) :=
  (off (D v),vec E D i v)
theorem count (a : 2^128≤n) (l : F.h k<F.h r) (d : Ok F)
    (h : ∀ v∈V, Chosen F j r k L R z v (D v))
    (s : ∀ y∈E, ∀ v∈V, i y v∈(D v).S ∧ low (D v) (i y v)=y) :
    (V.image (data E D i)).card ≤ (cap n+1)*W n (F.h k)^E.card := by
  let m := W n (F.h k)
  have pos : 0<m := by unfold m W;positivity
  let T := ↥E → Fin m
  let f : ℕ × (↥E → ℤ) → ℕ × T :=
    fun p => (p.1,fun y => ⟨(p.2 y).toNat%m,Nat.mod_lt _ pos⟩)
  have C : (range (cap n+1) ×ˢ (univ : Finset T)).card=(cap n+1)*W n (F.h k)^E.card := by
    simp [T,m]
  rw [←C]
  apply card_le_card_of_injOn f
  · intro x t
    obtain ⟨v,u,rfl⟩ := mem_image.mp t
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (small (h v u))),mem_univ _⟩
  intro x p y q e
  obtain ⟨v,t,rfl⟩ := mem_image.mp p
  obtain ⟨w,u,rfl⟩ := mem_image.mp q
  have P : off (D v)=off (D w) := congrArg Prod.fst e
  refine Prod.ext P ?_
  funext o
  have A := s o o.2 v t
  have B := s o o.2 w u
  have H := A.2.trans B.2.symm
  have J := unit a l d (h v t) (h w u) A.1 B.1 H P
  have K := unit a l d (h w u) (h v t) B.1 A.1 H.symm P.symm
  have Y := congrArg Fin.val (congrFun (congrArg Prod.snd e) o)
  change (↑(raw (D v) (i o v)):ℤ).toNat%m=(↑(raw (D w) (i o w)):ℤ).toNat%m at Y
  rw [Int.toNat_natCast,Int.toNat_natCast] at Y
  change (raw (D v) (i o v):ℤ)=raw (D w) (i o w)
  have U := Nat.mod_add_div (raw (D v) (i o v)) m
  have Z := Nat.mod_add_div (raw (D w) (i o w)) m
  change raw (D v) (i o v)<raw (D w) (i o w)+m at J
  change raw (D w) (i o w)<raw (D v) (i o v)+m at K
  rcases lt_trichotomy (raw (D v) (i o v)/m) (raw (D w) (i o w)/m) with b|b|b
  · have := Nat.mul_le_mul_left m (Nat.succ_le_of_lt b)
    rw [Nat.mul_succ] at this;omega
  · rw [b] at U;omega
  have := Nat.mul_le_mul_left m (Nat.succ_le_of_lt b)
  rw [Nat.mul_succ] at this;omega
theorem realCount (a : 2^128≤n) (l : F.h k<F.h r) (d : Ok F)
    (h : ∀ v∈V, Chosen F j r k L R z v (D v))
    (s : ∀ y∈E, ∀ v∈V, i y v∈(D v).S ∧ low (D v) (i y v)=y) :
    (V.image (vec E D i)).card ≤ (cap n+1)*W n (F.h k)^E.card := by
  have e : V.image (vec E D i)=(V.image (data E D i)).image Prod.snd := by rw [image_image];rfl
  rw [e]
  exact card_image_le.trans (count a l d h s)
theorem exactScale (n k : ℕ) : cap n*W n k=A n k := by
  unfold W A depth
  rw [pow_succ 2 (k-height n)]
  ring
theorem obstruction (a : 5000≤n) (l : F.h k<F.h r) (d : Ok F)
    (h : ∀ v∈V, Chosen F j r k L R z v (D v)) {m : ℕ} (p : 0<m) :
    V.card < W n (F.h k) ∧ V.card < (cap n+1)*W n (F.h k)^m := by
  have t : F.h r-F.h k≤F.h k-height n := by
    have b := Nat.pow_le_pow_left (show 1000*(n+2)≤1001*(n+1) by omega) 6
    rw [mul_pow,mul_pow] at b
    have := (d.2 r).1.2
    have := (d.2 k).1.1
    unfold height;omega
  have E := (choices a l h).trans (Nat.pow_le_pow_right (by decide : 0<2) t)
  have H : V.card<W n (F.h k) := by unfold W;have := Nat.two_pow_pos (F.h k-height n);omega
  refine ⟨H,H.trans_le ?_⟩
  exact le_trans (Nat.le_self_pow (by omega : m≠0) _) (Nat.le_mul_of_pos_left _ (by omega))
#print axioms realCount
#print axioms obstruction
end
end GuardLinkFullCount
