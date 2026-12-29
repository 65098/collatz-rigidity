-- Lean 4.30.0-rc2. Clock-only propagation through an arbitrary number of shared resolutions.
import IslandPortRatioRelay
namespace IslandPortRatioChain
open IslandPortRatioRelay GuardDualTable GuardLinkFan GuardLinkSuffix GuardLinkTotal
open ForestPivotPacking StripTriStamp StripTriGraph Finset Classical
noncomputable section
variable {n : ℕ} {F : Data n} {j r k : Fin (n+1)} {L R : Finset ℕ} {z v w : ℕ}
variable {P Q : Port n}
def fits (n H h : ℕ) := 16*2^(H-h)+2<radix n
inductive Reach (P Q : Port n) (start : ℕ) : ℕ → Prop where
  | self : Reach P Q start start
  | next {H h : ℕ} : Reach P Q start H → Link P Q h → fits n H h → Reach P Q start h

theorem travel {x y H h : ℕ} (a : 2^128≤n) (p : Valid P x) (q : Valid Q y)
    (t : Reach P Q H h) (b : Tight n H (dx P x-dx Q y)) : Tight n h (dx P x-dx Q y) := by
  induction t with
  | self => exact b
  | next _ T s ih => exact (propagate a p q T ih s).2

def middle (g : Chosen F j r k L R z v P) (f : Chosen F j r k L R z w Q) :
    Link P Q (F.h r) := by
  have M := g.2.2.1.2.2.1
  have C := g.2.2.1.2.2.2.2.1
  have D := f.2.2.1.2.2.2.2.1
  have t : tag (P.D P.i) P.b=tag (Q.D Q.i) Q.b :=
    congrArg (fun s : Code => s.1.2.1) (C.trans D.symm)
  exact ⟨P.b,Q.b,false,false,M,congrArg (fun v : Tag => 3^v.1.1.2) t,
    congrArg (fun v : Tag => 2^v.1.1.1) t⟩
def bottom (g : Chosen F j r k L R z v P) (f : Chosen F j r k L R z w Q) :
    Link P Q (F.h k) := by
  have M := g.2.2.1.2.2.2.1
  have C := g.2.2.1.2.2.2.2.1
  have D := f.2.2.1.2.2.2.2.1
  have t : tag (P.D P.i) P.c=tag (Q.D Q.i) Q.c :=
    congrArg (fun s : Code => s.1.2.2) (C.trans D.symm)
  exact ⟨P.c,Q.c,true,true,M,congrArg (fun v : Tag => 3^v.1.2.2) t,
    congrArg (fun v : Tag => 2^v.1.2.1) t⟩

theorem distance {H : ℕ} (a : 2^128≤n) (l : F.h k<F.h r)
    (g : Chosen F j r k L R z v P) (f : Chosen F j r k L R z w Q)
    (t : Reach P Q (F.h r) H) (u : ¬Disjoint (lows P) (lows Q)) :
    |(v:ℤ)-w| ≤ 16*(2:ℤ)^(H-F.h k)+2 := by
  obtain ⟨b,c,d⟩ := not_disjoint_iff.mp u
  obtain ⟨x,p,rfl⟩ := mem_image.mp c
  obtain ⟨y,q,e⟩ := mem_image.mp d
  have X : Valid P x := ⟨g.1.1.1.1,g.2.1,p⟩
  have Y : Valid Q y := ⟨f.1.1.1.1,f.2.1,q⟩
  have h := upstream (by omega) l g f p q e.symm
  obtain ⟨A,_,M,_,C,_⟩ := g.2.2.1
  obtain ⟨B,_,N,_,D,_⟩ := f.2.2.1
  have i : mid P P.i=mid Q Q.i := (determine (by omega) A B (M.trans N.symm)
    (congrArg (fun s : Code => s.1.2.1) (C.trans D.symm)) (congrArg Prod.snd (C.trans D.symm))).1
  have s : Equal (middle g f) x y := by
    change (mid P x:ℤ)-mid P P.i=(mid Q y:ℤ)-mid Q Q.i
    rw [h,i]
  have m := travel a X Y t (tighten a X Y _ s)
  have b0 := jump a X Y (bottom g f) m
  change |((low P x:ℤ)-(P.D P.i).v P.c)-((low Q y:ℤ)-(Q.D Q.i).v Q.c)|≤_ at b0
  rw [g.2.2.2.2.1,f.2.2.2.2.1,e,show ((low P x:ℤ)-v)-(low P x-w)=-(v-w:ℤ) by ring,abs_neg] at b0
  exact b0
theorem disjoint {H : ℕ} (a : 2^128≤n) (l : F.h k<F.h r)
    (g : Chosen F j r k L R z v P) (f : Chosen F j r k L R z w Q)
    (t : Reach P Q (F.h r) H) (u : fits n H (F.h k)) (d : v≠w) :
    Disjoint (lows P) (lows Q) := by
  by_contra b
  have m := distance a l g f t b
  have e : v%radix n=w%radix n := by
    rw [← g.2.2.2.2.1,← f.2.2.2.2.1]
    exact congrArg (fun c : Code => c.1.2.2.2.2.2) (g.2.2.1.2.2.2.2.1.trans f.2.2.1.2.2.2.2.1.symm)
  have p : (radix n:ℤ)∣(v:ℤ)-w := Nat.modEq_iff_dvd.mp (show Nat.ModEq (radix n) w v from e.symm)
  have q : (radix n:ℤ)∣|(v:ℤ)-w| := by
    rcases le_total (w:ℤ) v with i|i
    · rwa [abs_of_nonneg (by omega)]
    rwa [abs_of_nonpos (by omega),dvd_neg]
  have y := Int.le_of_dvd (abs_pos.mpr (by omega)) q
  unfold fits at u
  exact (not_le_of_gt (by exact_mod_cast u : 16*(2:ℤ)^(H-F.h k)+2<radix n)) (y.trans m)
#print axioms disjoint
end
end IslandPortRatioChain
