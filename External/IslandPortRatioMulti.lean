-- Lean 4.30.0-rc2, imports the external bridge.
import IslandPortRatioLevels
namespace IslandPortRatioMulti
open IslandPortRatioRelay IslandPortRatioChain IslandPortRatioLevels
open GuardDualTable GuardLinkFan GuardLinkSuffix GuardLinkTotal
open ForestPivotPacking StripTriStamp StripTriGraph Finset Classical
noncomputable section
variable {n : ℕ} {F : Data n} {j r k : Fin (n+1)} {L R V : Finset ℕ} {z y b : ℕ}
variable {P : ℕ → Port n} {i : ℕ → ℕ}
theorem bound (a : 2^128≤n) (l : F.h k<F.h r)
    (g : ∀ v∈V, Chosen F j r k L R z v (P v))
    (u : ∀ v∈V, i v∈(P v).S ∧ low (P v) (i v)=y)
    (t : Schedule P i (F.h k) V (F.h r) b) : V.card≤b := by
  have d : ∀ v∈V, Valid (P v) (i v) :=
    fun v m => ⟨(g v m).1.1.1.1,(g v m).2.1,(u v m).1⟩
  apply cost a t d
  · intro v m w o
    have G := g v m
    have J := g w o
    have h := upstream (by omega) l G J (u v m).1 (u w o).1 ((u v m).2.trans (u w o).2.symm)
    obtain ⟨A,_,M,_,C,_⟩ := G.2.2.1
    obtain ⟨B,_,N,_,D,_⟩ := J.2.2.1
    have e : mid (P v) (P v).i=mid (P w) (P w).i := (determine (by omega) A B (M.trans N.symm)
      (congrArg (fun s : Code => s.1.2.1) (C.trans D.symm)) (congrArg Prod.snd (C.trans D.symm))).1
    apply tighten a (d v m) (d w o) (middle G J)
    change (mid (P v) (i v):ℤ)-mid (P v) (P v).i=(mid (P w) (i w):ℤ)-mid (P w) (P w).i
    rw [h,e]
  · intro v m w o H q
    have s := jump a (d v m) (d w o) (bottom (g v m) (g w o)) q
    change |((low (P v) (i v):ℤ)-((P v).D (P v).i).v (P v).c)-
      ((low (P w) (i w):ℤ)-((P w).D (P w).i).v (P w).c)|≤_ at s
    rw [(g v m).2.2.2.2.1,(g w o).2.2.2.2.1,(u v m).2,(u w o).2,
      show ((y:ℤ)-v)-(y-w)=-(v-w:ℤ) by ring,abs_neg] at s
    exact s
  intro v m w o
  rw [← (g v m).2.2.2.2.1,← (g w o).2.2.2.2.1]
  exact congrArg (fun c : Code => c.1.2.2.2.2.2)
    ((g v m).2.2.1.2.2.2.2.1.trans (g w o).2.2.1.2.2.2.2.1.symm)

def Common (P : ℕ → Port n) (V : Finset ℕ) (h : ℕ) :=
  ∃ (c : ℕ → Col n) (side : ℕ → Bool) (A M : ℕ), ∀ v∈V,
    ((P v).D (P v).i).h (c v)=h ∧ mult (P v) (c v) (side v)=A ∧ den (P v) (c v) (side v)=M

theorem split {h : ℕ} (q : Common P V h) (i : ℕ → ℕ) :
    ∃ f, ∀ T⊆V, layer P i T h f := by
  obtain ⟨c,s,A,M,g⟩ := q
  refine ⟨fun v => dz (P v) (i v) (c v) (s v),?_⟩
  intro T u v t w o
  obtain ⟨x,d,e⟩ := g v (u t)
  obtain ⟨_,j,k⟩ := g w (u o)
  exact ⟨⟨c v,c w,s v,s w,x,d.trans j.symm,e.trans k.symm⟩,rfl,rfl⟩
#print axioms bound
#print axioms split
end
end IslandPortRatioMulti
