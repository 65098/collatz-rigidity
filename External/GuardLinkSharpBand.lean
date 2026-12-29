-- Lean 4.30.0-rc2. Count distinct real source pairs, without counting repeated copies.
import GuardLinkJointCount
namespace GuardLinkSharpBand
open GuardDualTable GuardLinkFan GuardLinkSuffix GuardLinkRestart GuardLinkTwinKeys
open GuardLinkCollapse GuardLinkCoupled GuardLinkJointCount ForestGateFamily Finset Classical
noncomputable section
variable {n : ℕ} {F : Data n} {j r k : Fin (n+1)} {L R V : Finset ℕ} {z : ℕ}
variable {D : ℕ → Port n} {i o : ℕ → ℕ}
def A (n k : ℕ) := 4*cap n*2^depth n k
theorem saving (n k : ℕ) : (2*rad n k+1)*(2*(n+2)^6) ≤ 2*A n k+1 := by
  unfold A rad cap depth
  rw [pow_succ 2 (k-height n)]
  have h := Nat.mul_le_mul_left ((n+2)^6) (Nat.two_pow_pos (k-height n))
  nlinarith only [h,Nat.zero_le ((n+2)^6)]
theorem distinct (a : 2^128≤n) (l : F.h k<F.h r) (d : Ok F)
    (h : ∀ v∈V, Chosen F j r k L R z v (D v))
    {y y'} (s : ∀ v∈V, i v∈(D v).S ∧ low (D v) (i v)=y)
    (t : ∀ v∈V, o v∈(D v).S ∧ low (D v) (o v)=y') :
    (V.image fun v => (raw (D v) (i v),raw (D v) (o v))).card ≤
      (2*A n (F.h k)+1)*(2*rad n (F.h k)+1) := by
  by_cases p : V.Nonempty
  · obtain ⟨w,b⟩ := p
    let f := fun e : ℕ × ℕ => ((e.1:ℤ)-raw (D w) (i w),
      ((e.1:ℤ)-raw (D w) (i w))-((e.2:ℤ)-raw (D w) (o w)))
    let J := fun m : ℕ => Icc (-(m:ℤ)) (m:ℤ)
    have count (m : ℕ) : (J m).card=2*m+1 := by unfold J;rw [Int.card_Icc];omega
    rw [←count,←count (rad n (F.h k)),←card_product]
    apply card_le_card_of_injOn f
    · intro e q
      obtain ⟨v,p,rfl⟩ := mem_image.mp q
      have g := (s w b).2.trans (s v p).2.symm
      have m := short (by omega) l (h w b) (h v p) (s w b).1 (s v p).1 g
      have u := short (by omega) l (h v p) (h w b) (s v p).1 (s w b).1 g.symm
      have H := coupled a (h w b) (h v p) (s w b).1 (s v p).1 (t w b).1 (t v p).1
        g ((t w b).2.trans (t v p).2.symm)
      have K := (d.2 k).1.1
      apply mem_product.mpr
      constructor
      · apply mem_Icc.mpr
        dsimp only [f,A]
        omega
      apply mem_Icc.mpr
      rw [←abs_le]
      apply le_of_mul_le_mul_left _ (show (0:ℤ)<2^height n by positivity)
      unfold rad
      push_cast
      rw [←mul_assoc,mul_comm ((2:ℤ)^height n) 16,mul_assoc,←pow_add,
        Nat.add_sub_of_le (show height n≤F.h k by unfold height;omega)]
      exact H
    rintro ⟨x,y⟩ _ ⟨u,v⟩ _ e
    simp only [f,Prod.mk.injEq] at e ⊢
    omega
  simp [not_nonempty_iff_eq_empty.mp p]
#print axioms distinct
#print axioms saving
end
end GuardLinkSharpBand
