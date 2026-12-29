-- Lean 4.30.0-rc2. No exogenous shift list.
import IslandPortRatioShift
import GuardLinkCost
namespace IslandPortRatioCost
open GuardDualTable GuardLinkFan GuardLinkSuffix GuardLinkTotal GuardLinkCost
open IslandPortRatioShift Finset Classical
noncomputable section
variable {n : ℕ} {F : Data n} {j r k : Fin (n+1)} {L R : Finset ℕ} {z : ℕ}
variable {D : ℕ → Port n}
def bank (R : Finset ℕ) (D : ℕ → Port n) (d y : ℕ) :=
  R.biUnion fun v => (((D v).S.erase (D v).i).filter (fun i => low (D v) i=y)).image
    (shift d (D v))
theorem size (a : 2^128≤n) (l : F.h k<F.h r)
    (h : ∀ v∈R, Chosen F j r k L R z v (D v)) (y : ℕ) :
    (bank R D (F.h r-F.h k) y).card ≤ error n (F.h r) (F.h k)+1 := by
  let A := bank R D (F.h r-F.h k) y
  have cmp : ∀ x∈A, ∀ w∈A, x≤w+error n (F.h r) (F.h k) := by
    intro x p w q
    obtain ⟨v,t,e⟩ := mem_biUnion.mp p
    obtain ⟨v',t',e'⟩ := mem_biUnion.mp q
    obtain ⟨i,f,rfl⟩ := mem_image.mp e
    obtain ⟨i',f',rfl⟩ := mem_image.mp e'
    obtain ⟨d,g⟩ := mem_filter.mp f
    obtain ⟨d',g'⟩ := mem_filter.mp f'
    have s := (mem_erase.mp d).2
    have s' := (mem_erase.mp d').2
    exact diameter a l (h v t) (h v' t') s s' (upstream (by omega) l (h v t)
      (h v' t') s s' (g.trans g'.symm))
  by_cases p : A.Nonempty
  · have q : A ⊆ Icc (A.min' p) (A.min' p+error n (F.h r) (F.h k)) :=
      fun _ t => mem_Icc.mpr ⟨min'_le _ _ t,cmp _ t _ (min'_mem _ _)⟩
    apply (card_le_card q).trans
    rw [Int.card_Icc];omega
  change A.card≤_
  simp [not_nonempty_iff_eq_empty.mp p]

theorem cost (a : 2^128≤n) (l : F.h k<F.h r)
    (h : ∀ v∈R, Chosen F j r k L R z v (D v)) :
    let b := error n (F.h r) (F.h k)+1
    R.card*(N n-1+b) ≤ (used R D ∪ R).card*b := by
  intro b
  apply GuardLinkCost.budget (by omega) l h (J:=bank R D (F.h r-F.h k)) (fun y _ => size a l h y)
  intro v t i s d
  exact mem_biUnion.mpr ⟨v,t,mem_image_of_mem _ (mem_filter.mpr ⟨mem_erase.mpr ⟨d,s⟩,rfl⟩)⟩
#print axioms cost
end
end IslandPortRatioCost
