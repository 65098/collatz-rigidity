-- Lean 4.30.0-rc2. All charged landings lie outside the entire prescribed right set.
import GuardLinkTotal
namespace GuardLinkCost
open GuardDualTable GuardLinkFan GuardLinkSuffix GuardLinkTotal Finset Classical
noncomputable section
variable {n : ℕ} {F : Data n} {j r k : Fin (n+1)} {L R : Finset ℕ} {z : ℕ}
variable {D : ℕ → Port n}
def used (R : Finset ℕ) (D : ℕ → Port n) :=
  R.biUnion fun v => ((D v).S.erase (D v).i).image (low (D v))
theorem fresh (a : 5000≤n) (l : F.h k<F.h r)
    (h : ∀ v∈R, Chosen F j r k L R z v (D v)) : Disjoint (used R D) R := by
  apply disjoint_left.mpr
  intro w b p
  obtain ⟨v,m,u⟩ := mem_biUnion.mp b
  obtain ⟨x,r,e⟩ := mem_image.mp u
  have g := h v m
  have f := h w p
  have H := upstream a l g f (mem_erase.mp r).2 f.2.1 (e.trans f.2.2.2.2.1.symm)
  obtain ⟨A,_,M,_,C,_⟩ := g.2.2.1
  obtain ⟨B,_,N,_,E,_⟩ := f.2.2.1
  have Z := (StripTriStamp.determine a B A (N.trans M.symm)
    (congrArg (fun s : StripTriGraph.Code => s.1.2.1) (E.trans C.symm))
    (congrArg Prod.snd (E.trans C.symm))).1
  have inj := (ForestCoreSync.matching g.1.1.1.1.1.1.1.1 (D v).b (D v).b).1
  exact (mem_erase.mp r).1 (inj (mem_erase.mp r).2 g.2.1 (H.trans Z))
theorem budget (a : 5000≤n) (l : F.h k<F.h r)
    (h : ∀ v∈R, Chosen F j r k L R z v (D v))
    {J : ℕ → Finset ℤ} {b : ℕ} (size : ∀ y∈used R D, (J y).card≤b)
    (cover : ∀ v∈R, ∀ i∈(D v).S, i≠(D v).i →
      shift (F.h r-F.h k) (D v) i∈J (low (D v) i)) :
    R.card*(N n-1+b) ≤ (used R D ∪ R).card*b := by
  have c := charge (Y:=used R D) (J:=J) a l h (fun v m i t e =>
    ⟨mem_biUnion.mpr ⟨v,m,mem_image_of_mem _ (mem_erase.mpr ⟨e,t⟩)⟩,cover v m i t e⟩)
  have p := c.trans (sum_le_sum size)
  rw [sum_const,smul_eq_mul] at p
  rw [card_union_of_disjoint (fresh a l h),add_mul,mul_add]
  exact Nat.add_le_add_right p _
#print axioms fresh
#print axioms budget
end
end GuardLinkCost
