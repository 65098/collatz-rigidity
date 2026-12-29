-- Lean 4.30.0-rc2. Adapt ForestRectLeft to all live projections.
-- Arbitrary cross pairs are protected even when they need not be edges.
import StripLooseFar
import ForestTriBlock
namespace StripLooseProduct
open GuardDualTable ForestLateTable StripBucketJoint StripTriGraph StripTriStamp StripGateBridge
open StripTriNetwork StripLooseConflict StripLooseClosed StripTriCost GuardLinkRect
open ForestTriUnique GuardLinkScale Finset Classical
noncomputable section
variable {n : ℕ}
def left (F : Data n) (j r k : Col n) := (slice F j r k).image Prod.fst
def right (F : Data n) (j r k : Col n) := (slice F j r k).image Prod.snd
theorem residue {n : ℕ} {F : Data n} {j r k : Fin (n+1)} 
    (a : 5000≤n) (d : Ok F) (o : F.h r<F.h j) {z} (x : z∈left F j r k) :
    hi F j % 2^(precision n-(F.h j-F.h r)) =
      U (F.h j) (precision n) (tag F j) z % 2^(precision n-(F.h j-F.h r)) := by
  obtain ⟨⟨z1,v⟩,u0,rfl⟩ := mem_image.mp x
  obtain ⟨W,E,g,i,u,J,M,K,h,b,_,c,e⟩ := again u0
  have q := ok (source g.1.1 u)
  have v := overlap a q (show (E i).h M<(E i).h J by omega)
  have t : tag (E i) J = tag F j := congrArg (fun s : Code => s.1.1) c
  have m : hi (E i) M = hi F r := congrArg Prod.snd c
  rw [← (recover a q J).1,h,b,t,(Prod.mk.inj e).1,m] at v
  exact (overlap a d o).trans v.symm

theorem disjoint {n : ℕ} {S : Finset ℕ} {D : ℕ → Data n} (a : 5000≤n)
    (g : live S D) {i l} (u : i∈S) (v : l∈S) (ne : i≠l) {j r k : Fin (n+1)}
    (o : (D i).h r<(D i).h j)
     : Disjoint (left (D i) j r k) (left (D l) j r k) := by
  apply disjoint_left.mpr
  intro z x y
  have d := g.1.1
  have s := d.1.1.1.1.2.1 i u l v
  have m := residue a (ok (source d u)) o x
  have h := ForestTriBlock.fixed a d u v o
  dsimp only at h
  rw [(s j).1,(s r).1,d.2.2.1 i u l v j] at m
  rw [(s j).1,(s r).1] at o h
  have e := m.trans (residue a (ok (source d v)) o y).symm
  apply ne
  apply ForestLateTable.inject a d j u v
  let B := 2^(precision n-((D l).h j-(D l).h r))
  exact (Nat.mod_add_div _ B).symm.trans ((congrArg₂ Nat.add e
    (congrArg (B * ·) h)).trans (Nat.mod_add_div _ B))


theorem mixed {F : Data n} {j r k J K : Col n} {z v}
    (a : 2^128≤n) (d : Ok F) (w : Clear F) (h : F.h K+14≤F.h j)
    (u : z∈left F j r k) (s : v∈right F J r K) : Protected n z v := by
  have ge : 5000≤n := by omega
  obtain ⟨⟨x,y⟩,q,rfl⟩ := mem_image.mp u
  obtain ⟨⟨X,Y⟩,p,rfl⟩ := mem_image.mp s
  obtain ⟨W,E,g,i,t,b,c,l,h1,h2,_,e,f⟩ := again q
  obtain ⟨U,D,g0,i0,t0,B,C,L,_,H2,H3,e0,f0⟩ := again p
  have dx := ok (source g.1.1 t)
  have dy := ok (source g0.1.1 t0)
  have m := (middle ge dx d h2 e).1
  have m0 := (middle ge dy d H2 e0).1
  change Protected n x Y
  rw [← (Prod.mk.inj f).1,← (Prod.mk.inj f0).2]
  exact StripLooseFar.protect (A:=⟨c,C,false⟩) (i:=r) a w dx dy m m0
    (by change (E i).h c+(D i0).h L+14≤(E i).h b+(D i0).h C;omega)

theorem sizes {S : Finset ℕ} {D : ℕ → Data n} {i} {j r k}
    (a : 5000≤n) (g : live S D) (u : i∈S)
    (p : (D i).h k<(D i).h r) (q : (D i).h r<(D i).h j) :
    let F := D i
    lim n (F.h j) (F.h j-F.h r)<(left F j r k).card ∧
    lim n (F.h j) (F.h r-F.h k)<(right F j r k).card := by
  obtain ⟨b,c,_⟩ := StripTriCommon.common a g u p q
  exact ⟨c.trans_le (card_le_card (image_subset_image (filter_subset _ _))),
         b.trans_le (card_le_card (image_subset_image (filter_subset _ _)))⟩

#print axioms disjoint
#print axioms mixed
#print axioms sizes
end
end StripLooseProduct
