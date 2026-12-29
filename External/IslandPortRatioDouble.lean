-- Lean 4.30.0-rc2. Extension of ForestDoubleFork.Alternative preserving the exact synchronous subfamily.
import IslandPortRatioOutside
import ForestDoubleFork
namespace IslandPortRatioDouble
open GuardDualTable GuardLinkFan GuardLinkSuffix GuardLinkCost GuardLinkCohort
open ForestCommonFan GuardLinkRestart IslandPortRatioTicks Finset Classical
open StripRichFamily ForestRichBudget GateTest Filter
noncomputable section

open IslandPortRatioOutside IslandPortRatioAltitude IslandPortRatioScales IslandPortRatioRelay
open StripGateClock ForestPivotPacking
def Shape {n : ℕ} (F : Data n) (j r k : Fin (n+1)) (D : ℕ → Port n) (E V W : Finset ℕ) :=
  (∀ y∈E, (∀ v∈V,y<v) ∨ (∀ v∈V,v<y)) ∧
  (∀ y∈E,∀ b∈E,y≠b →
    (2:ℤ)^(F.h r-F.h k+n/2+gap ((n+2)^6)-3)≤|(y:ℤ)-b| ∧
    ∀ s, |(y:ℤ)-b|<(2:ℤ)^(s+1) →
      (∀ v∈V,∀ c, ((D v).D (D v).i).h c+gap ((n+2)^6)≤F.h k+s+3) ∧
      ∀ d, s+4≤d+gap ((n+2)^6) → F.h j<F.h k+d) ∧
  (let S := scales W (F.h r-F.h k+5)
   n/16<S.card ∧ ∀ s∈S, ∃ v∈W,∃ w∈W,v+2^s≤w ∧ w<v+2^(s+1) ∧
      ∀ d,d+5≤s → s+4≤d+gap ((n+2)^6) →
        IsEmpty (Link (D v) (D w) (F.h k+d)))

def Alternative {n : ℕ} (F : Data n) (j r k : Fin (n+1)) (R : Finset ℕ) (D : ℕ → Port n) :=
  let t := n/16
  2^t*(N n-1)<(used R D).card ∨
  ∃ E⊆used R D, E.card=2 ∧ ∃ V⊆hard F r k D R t,
    R.card≤V.card*2^(1+2*(t+1)) ∧
    (ticks D V (F.h k) (F.h r)).card≤n/4+(1+2*(t+1)) ∧
    ∃ W⊆V, 2^t<W.card ∧ Shape F j r k D E V W ∧ ∃ i : ℕ → ℕ → ℕ, ∀ y∈E,
      (∀ v∈V, i y v∈(D v).S ∧ i y v≠(D v).i ∧ low (D v) (i y v)=y) ∧
      (∀ v∈V,∀ o∈V, GuardLinkFiber.seen (D v) (i y v)=GuardLinkFiber.seen (D o) (i y o)) ∧
      ∀ c≤1, Sync (depth n (F.h k)) c D (i y) W

theorem upgrade {n : ℕ} {F : Data n} {j r k : Fin (n+1)} {L R : Finset ℕ} {z : ℕ}
    {D : ℕ → Port n} (a : 2^128≤n) (l : F.h k<F.h r) (m : F.h r+n/2≤F.h j)
    (h : ∀ v∈R, Chosen F j r k L R z v (D v)) (t : ForestDoubleFork.Alternative F r k R D) :
    Alternative F j r k R D := by
  rcases t with t|⟨E,b0,b1,V,c0,c1,c2,W,d0,d1,i,q⟩
  · exact .inl t
  refine .inr ⟨E,b0,b1,V,c0,c1,c2,W,d0,d1,?_,i,q⟩
  have g := fun v p => h v (mem_sdiff.mp (c0 p)).1
  have u (y) (f : y∈E) (v) (p : v∈V) : y∈lows (D v) := by
    obtain ⟨t0,_,e⟩ := (q y f).1 v p
    exact mem_image.mpr ⟨_,t0,e⟩
  obtain ⟨x,r0⟩ := card_pos.mp ((Nat.two_pow_pos _).trans d1)
  have r1 := d0 r0
  refine ⟨?_,?_,?_⟩
  · intro y f
    have z0 : y≠x := by
      obtain ⟨t0,t1,e⟩ := (q y f).1 x r1
      have G := g x r1
      have inj := (ForestCoreSync.matching G.1.1.1.1.1.1.1.1 (D x).c (D x).c).2
      exact fun j0 => t1 (inj t0 G.2.1 (e.trans (j0.trans G.2.2.2.2.1.symm)))
    have s := fun v p => side a l m (g x r1) (g v p) (u y f x r1) (u y f v p) z0
    rcases lt_or_gt_of_ne z0 with o|o
    · exact .inl fun v p => by have := s v p;omega
    exact .inr fun v p => by have := s v p;omega
  · intro y f b e d
    exact ⟨large a l m (g x r1) (u y f x r1) (u b e x r1) d,
      fun _ r => ⟨fun v p c => logBound a (g v p) (u y f v p) (u b e v p) d c r,
        fun _ o => outside a (g x r1) (u y f x r1) (u b e x r1) d r o⟩⟩
  obtain ⟨y,f⟩ := card_pos.mp (show 0<E.card by omega)
  obtain ⟨v0,v1⟩ := spread a l (fun v p => g v (d0 p)) (fun v p => u y f v (d0 p))
  exact ⟨lt_of_not_ge (fun e => d1.not_ge (v0.trans (Nat.pow_le_pow_right (by decide) e))),v1⟩
#print axioms upgrade
end
end IslandPortRatioDouble
