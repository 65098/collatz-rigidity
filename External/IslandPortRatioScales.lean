-- Lean 4.30.0-rc2. A finite set of integers realizes at least log2(card) dyadic distances.
import IslandPortRatioBanned
namespace IslandPortRatioScales
open GuardDualTable GuardLinkFan GuardLinkSuffix ForestPivotPacking Finset Classical
open IslandPortRatioChain IslandPortRatioRelay IslandPortRatioBanned
noncomputable section
def hit (V : Finset ℕ) (s : ℕ) := ∃ v∈V, ∃ w∈V, v+2^s≤w ∧ w<v+2^(s+1)
def scales (V : Finset ℕ) (H : ℕ) := (range H).filter (hit V)
theorem count {V : Finset ℕ} {H : ℕ} (u : ∀ v∈V,∀ w∈V,w<v+2^H) :
    V.card≤2^(scales V H).card := by
  induction H generalizing V with
  | zero =>
    simp [scales]
    exact card_le_one.mpr fun v a w b => by
      have := u v a w b
      have := u w b v a
      simp only [pow_zero] at *;omega
  | succ H ih =>
    by_cases e : hit V H
    · by_cases p : V.Nonempty
      · let x := V.min' p
        let A := V.filter fun v => v<x+2^H
        let B := V.filter fun v => ¬v<x+2^H
        have m : A.card+B.card=V.card := card_filter_add_card_filter_not _
        have b (T : Finset ℕ) (t : T⊆V) (d : ∀ v∈T,∀ w∈T,w<v+2^H) :
            T.card≤2^(scales V H).card := by
          apply (ih d).trans
          apply Nat.pow_le_pow_right (by decide)
          apply card_le_card
          intro i q
          obtain ⟨l,v,a,w,c,f⟩ := mem_filter.mp q
          exact mem_filter.mpr ⟨l,v,t a,w,t c,f⟩
        have a0 := b A (filter_subset _ _) (by
          intro v i w j
          have l : x≤v := min'_le V v (mem_filter.mp i).1
          have := (mem_filter.mp j).2
          omega)
        have b0 := b B (filter_subset _ _) (by
          intro v i w j
          have := (mem_filter.mp i).2
          have r := u x (min'_mem V p) w (mem_filter.mp j).1
          rw [pow_succ] at r;omega)
        have t : H∉scales V H := by simp [scales]
        have j : scales V (H+1)=insert H (scales V H) := by
          unfold scales;rw [range_add_one,filter_insert];simp [e]
        rw [j,card_insert_of_notMem t,pow_succ];omega
      simp [not_nonempty_iff_eq_empty.mp p]
    have j : scales V (H+1)=scales V H := by
      unfold scales;rw [range_add_one,filter_insert];simp [e]
    rw [j]
    apply ih
    intro v i w b
    exact lt_of_not_ge fun l => e ⟨v,i,w,b,l,u v i w b⟩

variable {n : ℕ} {F : Data n} {j r k : Fin (n+1)} {L R V : Finset ℕ}
variable {z y : ℕ} {P : ℕ → Port n}
theorem spread (a : 2^128≤n) (l : F.h k<F.h r)
    (g : ∀ v∈V, Chosen F j r k L R z v (P v)) (p : ∀ v∈V,y∈lows (P v)) :
    let S := scales V (F.h r-F.h k+5)
    V.card≤2^S.card ∧ ∀ s∈S, ∃ v∈V,∃ w∈V,v+2^s≤w ∧ w<v+2^(s+1) ∧
      ∀ d,d+5≤s → s+4≤d+StripGateClock.gap ((n+2)^6) →
        IsEmpty (Link (P v) (P w) (F.h k+d)) := by
  intro S
  have m (v) (i : v∈V) (w) (b : w∈V) : ¬Disjoint (lows (P v)) (lows (P w)) :=
    not_disjoint_iff.mpr ⟨y,p v i,p w b⟩
  constructor
  · apply count
    intro v i w b
    have rr := distance a l (g v i) (g w b) .self (m v i w b)
    rw [abs_le,show (2:ℤ)^(F.h r-F.h k)=((2^(F.h r-F.h k):ℕ):ℤ) by norm_cast] at rr
    rw [pow_add];have := Nat.two_pow_pos (F.h r-F.h k)
    omega
  intro s t
  obtain ⟨_,v,i,w,b,e,u⟩ := mem_filter.mp t
  refine ⟨v,i,w,b,e,u,?_⟩
  intro d o q
  have f : |(v:ℤ)-w|=(w:ℤ)-v := by rw [abs_of_nonpos (by omega)];ring
  have c : (2:ℤ)^s≤|(v:ℤ)-w| := by rw [f,show (2:ℤ)^s=((2^s:ℕ):ℤ) by norm_cast];omega
  have h : |(v:ℤ)-w|<(2:ℤ)^(s+1) := by rw [f,show (2:ℤ)^(s+1)=((2^(s+1):ℕ):ℤ) by norm_cast];omega
  exact ⟨fun T => m v i w b (apart a (g v i) (g w b) c h o q T)⟩
#print axioms spread
end
end IslandPortRatioScales
