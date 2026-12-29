-- Lean 4.30.0-rc2. Repeated non-designated middle. Cardinal and diameter costs.
import GuardLinkSuffix
namespace GuardLinkDelta
open GuardDualTable GuardLinkFan GuardLinkSuffix GuardLinkCrowd Finset Classical
noncomputable section
variable {n : ℕ} {F : Data n} {j r k : Fin (n+1)} {L R : Finset ℕ} {z : ℕ}
theorem bound {V : Finset ℕ} {D : ℕ → Port n} {i : ℕ → ℕ} {y : ℕ}
    (a : 5000≤n) (l : F.h k<F.h r)
    (h : ∀ v∈V, Chosen F j r k L R z v (D v))
    (u : ∀ v∈V, i v∈(D v).S ∧ mid (D v) (i v)=y) :
    let d := F.h r-F.h k
    let A := fun v => shift d (D v) (i v)
    let B := fun v => low (D v) (i v)
    let C := fun v => (tail d (D v) (i v) : ℤ)
    V.card ≤ (V.image A).card*(V.image B).card ∧
    ∀ s t : ℤ, ∀ m b : ℕ, (∀ v∈V,s≤A v ∧ A v≤s+m ∧ t≤C v ∧ C v≤t+b) →
      V.card ≤ m+b+1 := by
  intro d A B C
  constructor
  · rw [← card_product]
    apply card_le_card_of_injOn (fun v => (A v,B v))
    · exact fun v w => mem_product.mpr ⟨mem_image_of_mem _ w,mem_image_of_mem _ w⟩
    intro v w p q e
    obtain ⟨r1,r2⟩ := Prod.mk.inj e
    exact (decode a l (h v w) (h p q) (u v w).1 (u p q).1
      ((u v w).2.trans (u p q).2.symm) r1).mp r2
  intro s t m b g
  let I := Finset.Icc (t-s-m) (t+b-s)
  have H : V.card≤I.card := by
    apply card_le_card_of_injOn (fun v => (tail d (D v) (D v).i : ℤ))
    · intro v w
      apply mem_Icc.mpr
      dsimp only
      have E : A v=C v-tail d (D v) (D v).i := rfl
      have := g v w
      omega
    intro v w p q e
    exact (pivot a l (h v w) (h p q)).mpr (Int.ofNat_inj.mp e)
  unfold I at H
  rw [Int.card_Icc] at H
  omega
theorem spread (a : 5000≤n) (l : F.h k<F.h r)
    {D : ℕ → Port n} (h : ∀ v∈R, Chosen F j r k L R z v (D v))
    {y q} (m : y∈rich R D q) :
    let V := fiber R D y
    ∃ i : ℕ → ℕ, (∀ v∈V, i v∈(D v).S ∧ i v≠(D v).i ∧ mid (D v) (i v)=y) ∧
      q < (V.image fun v => shift (F.h r-F.h k) (D v) (i v)).card *
        (V.image fun v => low (D v) (i v)).card := by
  intro V
  have e (v) (w : v∈V) : ∃ i, i∈(D v).S ∧ i≠(D v).i ∧ mid (D v) i=y := by
    obtain ⟨i,p,r⟩ := mem_image.mp (mem_filter.mp w).2
    exact ⟨i,(mem_erase.mp p).2,(mem_erase.mp p).1,r⟩
  choose! i u using e
  exact ⟨i,u,lt_of_lt_of_le (mem_filter.mp m).2
    (bound (V:=V) (D:=D) (i:=i) (y:=y) a l (fun v w => h v (mem_filter.mp w).1)
      (fun v w => ⟨(u v w).1,(u v w).2.2⟩)).1⟩
#print axioms bound
#print axioms spread
end
end GuardLinkDelta
