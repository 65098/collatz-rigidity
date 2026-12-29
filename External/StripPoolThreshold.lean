-- Lean 4.30.0-rc2. For one word, convert past misses to distinct terminal competitors.
import StripPoolTerminal
namespace StripPoolThreshold
open ForestGateFamily GuardLinkFan Finset Classical GateTest Filter
open StripPoolSample StripPoolPolicy StripPoolBlind StripPoolOnline StripPoolWindow StripPoolRank
open IslandPortRatioPoolWord IslandPortRatioPalette IslandPortRatioOrdered ForestPoolPairs
open StripPoolTerminal
noncomputable section
variable {n i j y s : ℕ} {f : ℕ → Sample n} {V : Finset ℕ}
def hot (f : ℕ → Sample n) (i s : ℕ) :=
  (range (2^bits n)).filter fun z => s<(seen f i z).card
def turn (f : ℕ → Sample n) (i s y : ℕ) :=
  (seen f i y).filter fun j => s≤(seen f j y).card

theorem price (a : 2^128≤n) (o : Ordered (count n) (fun _ => True) f)
    (c : Chose (popular n) f (count n))
    (u : V⊆range (count n)) (k : ∀ i∈V,∀ j∈V,key (F f i)=key (F f j)) :
    (V.biUnion (finalWords f)).card=V.card*num n := by
  have d (i) (t : i∈V) (j) (l : j∈V) (p : i<j) :
      Disjoint (finalWords f i) (finalWords f j) :=
    (terminal a o (mem_range.mp (u l)) p (k i t j l)).mono_right
      (volume a o c (mem_range.mp (u l))).1
  rw [card_biUnion]
  · rw [← smul_eq_mul,←sum_const]
    exact sum_congr rfl fun i t => (volume a o c (mem_range.mp (u t))).2
  intro i t j l e
  rcases lt_or_gt_of_ne e with b|b
  · exact d i t j l b
  exact (d j l i t b).symm

theorem skipped (f : ℕ → Sample n) (i s y : ℕ) :
    (seen f i y).card-s≤(turn f i s y).card := by
  let A := seen f i y \ turn f i s y
  have h : A.card ≤ s := by
    rcases A.eq_empty_or_nonempty with b|b
    · simp [b]
    let j := A.max' b
    obtain ⟨p,d⟩ := mem_sdiff.mp (show j∈A from max'_mem ..)
    have e := (mem_filter.mp p).2.1
    have z : (seen f j y).card<s := lt_of_not_ge fun l => d (mem_filter.mpr ⟨p,l⟩)
    have t : A⊆insert j (seen f j y) := by
      intro k u
      obtain ⟨_,w,g⟩ := mem_filter.mp (mem_sdiff.mp u).1
      exact mem_insert.mpr (or_iff_not_imp_left.mpr fun ne => mem_filter.mpr
        ⟨mem_range.mpr (lt_of_le_of_ne (le_max' A k u) ne),w.trans e.symm,g⟩)
    exact (card_le_card t).trans ((card_insert_le ..).trans z)
  have := card_le_card_sdiff_add_card (s:=seen f i y) (t:=turn f i s y)
  unfold A at h;omega

theorem threshold (a : 2^128≤n) (o : Ordered (count n) (fun _ => True) f)
    (c : Chose (popular n) f (count n)) (e : i<count n) (t : y∈words (F f i))
    (p : s<(seen f i y).card) :
    ((seen f i y).card-s)*num n+1≤(hot f i s).card := by
  let V := turn f i s y
  have info (j) (u : j∈V) : j < i ∧ key (F f j)=key (F f i) ∧
      y∈words (F f j) ∧ s≤(seen f j y).card := by
    obtain ⟨r,g⟩ := mem_filter.mp u
    obtain ⟨m,b,x⟩ := mem_filter.mp r
    exact ⟨mem_range.mp m,b,x,g⟩
  have sub : V⊆range (count n) := fun j u => mem_range.mpr ((info j u).1.trans e)
  have k := fun j (u : j∈V) l (v : l∈V) => (info j u).2.1.trans (info l v).2.1.symm
  have b := price a o c sub k
  have no : y∉V.biUnion (finalWords f) := by
    intro h
    obtain ⟨j,u,g⟩ := mem_biUnion.mp h
    exact disjoint_left.mp (terminal a o e (info j u).1 (info j u).2.1) g t
  have big : insert y (V.biUnion (finalWords f))⊆hot f i s := by
    intro z w
    rcases mem_insert.mp w with rfl|v
    · exact mem_filter.mpr ⟨(supply a (peerReal (o.1 i e).1.1)).1 t,p⟩
    obtain ⟨j,u,g⟩ := mem_biUnion.mp v
    obtain ⟨l,d,r,m⟩ := info j u
    have q := l.trans e
    have fz := (volume a o c q).1 g
    refine mem_filter.mpr ⟨(supply a (peerReal (o.1 j q).1.1)).1 fz,?_⟩
    have lt : s≤(seen f j z).card := by
      obtain ⟨x,X,rfl⟩ := mem_image.mp g
      obtain ⟨row0,W,rfl⟩ := mem_image.mp r
      apply m.trans
      apply (chosen c q).2 x X row0 W
      intro h
      exact disjoint_left.mp (terminal a o e l d) (mem_image_of_mem _ h) t
    have grow : insert j (seen f j z)⊆seen f i z := by
      intro x R
      rcases mem_insert.mp R with rfl|w
      · exact mem_filter.mpr ⟨mem_range.mpr l,d,fz⟩
      obtain ⟨m1,m2,m3⟩ := mem_filter.mp w
      exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp m1).trans l),m2.trans d,m3⟩
    have r0 := card_le_card grow
    rw [card_insert_of_notMem (show j∉seen f j z from fun h =>
      (lt_irrefl _) (mem_range.mp (mem_filter.mp h).1))] at r0
    omega
  have h := card_le_card big
  rw [card_insert_of_notMem no,b] at h
  exact (Nat.add_le_add_right (Nat.mul_le_mul_right _ (skipped f i s y)) 1).trans h
#print axioms price
#print axioms skipped
#print axioms threshold
end
end StripPoolThreshold
