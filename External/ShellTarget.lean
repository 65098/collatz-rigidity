import ShellTotal

/-! A fixed destination leaves only two clock indices to count.
No assumptions on the orbit after the destination are required. -/
namespace ShellTarget
open Finset CrossScale Clock24 RecordEncode Q1Retention
open ShellSlope (width bounded fast)
open ShellSharp (rate rate_pos)
open ShellPull (heavy)
open Q3ShellCount (box)
variable {y z L h : ℕ} {U : Finset ℕ}

theorem count {A : ℕ}
    (a : ∀ z ∈ U, ∃ r ≤ h, RecordShort.bounded z r A ∧ run z r = y) :
    U.card ≤ (h+1)^2 * (h*A+1) := by
  choose! j l b e using a
  let key := fun z => (j z,odds z (j z))
  let P := range (h+1) ×ˢ range (h+1)
  have m : Set.MapsTo key U P := by
    intro z hz
    have u := l z hz
    have v := RecordShort.length z (j z)
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le u),
      mem_range.mpr (Nat.lt_succ_of_le (v.trans u))⟩
  rw [card_eq_sum_card_fiberwise m]
  apply le_trans (b:=∑ _k ∈ P, (h*A+1))
  · apply sum_le_sum
    rintro ⟨r,q⟩ hk
    have p := Nat.le_of_lt_succ (mem_range.mp (mem_product.mp hk).1)
    apply RecordShort.count (q:=q) (y:=y) p
    intro z hz
    obtain ⟨u,w⟩ := mem_filter.mp hz
    simp only [key,Prod.mk.injEq] at w
    obtain ⟨rfl,rfl⟩ := w
    exact ⟨b z u,rfl,e z u⟩
  simp [P,pow_two]

def candidate (L y z : ℕ) :=
  z%2=1 ∧ ∃ r, fast L (word z r) ∧ S^[r] z=y

theorem short (l : 0<L) (a : candidate L y z)
    (b : width L h * 3^odds z h < 2^h) :
    ∃ t ≤ h, RecordShort.bounded z t (width L h) ∧ run z t = y := by
  obtain ⟨o,r,f,e⟩ := a
  have t : (word z r).sum ≤ h :=
    le_of_not_gt (fun u => b.not_ge (bounded l o f le_rfl u.le))
  have u := (Competition.WordClock.pathClock (path o r)).1
  rw [List.sum_reverse,e] at u
  exact ⟨_,t,fun s hs => bounded l o f (hs.trans t) hs,u⟩

theorem coarse (l : 0<L)
    (b : U ⊆ Q3ShellCount.box h) (a : ∀ z ∈ U, candidate L y z) :
    U.card ≤ (heavy h (width L h)).card +
      (h+1)^2 * (h*width L h+1) := by
  let V := U \ heavy h (width L h)
  have d (z) (hz : z ∈ V) : width L h * 3^odds z h < 2^h :=
    lt_of_not_ge (fun e => (mem_sdiff.mp hz).2 (mem_filter.mpr ⟨b (mem_sdiff.mp hz).1,e⟩))
  have t := count (A:=width L h) (U:=V) (y:=y) (h:=h)
    (fun z hz => short l (a z (mem_sdiff.mp hz).1) (d z hz))
  have u : U ⊆ heavy h (width L h) ∪ V := by
    intro z hz
    by_cases e : z ∈ heavy h (width L h)
    · exact mem_union_left _ e
    exact mem_union_right _ (mem_sdiff.mpr ⟨hz,e⟩)
  exact (card_le_card u).trans ((card_union_le ..).trans (Nat.add_le_add_left t _))

theorem shell (l : 0<L) (b : U ⊆ box h) (a : ∀ z ∈ U, candidate L y z) :
    (U.card:ℝ) ≤ 11*((h:ℝ)+1)^3*(width L h:ℝ)*rate^h := by
  have t := Nat.cast_le (α:=ℝ) |>.mpr (coarse l b a)
  push_cast at t
  have e : (1:ℝ) ≤ width L h := by
    exact_mod_cast (show 1 ≤ width L h from Nat.two_pow_pos _)
  have r := rate_pos
  have d : (h:ℝ)*width L h+1 ≤ (h+1)*width L h := by linarith only [e]
  apply t.trans
  have one : (1:ℝ) ≤ 10*rate^h := by
    have := one_le_pow₀ (show (1:ℝ) ≤ rate by norm_num [rate]) (n:=h)
    linarith
  have u := mul_le_mul (mul_le_mul_of_nonneg_left one
    (sq_nonneg ((h:ℝ)+1))) d (by positivity) (by positivity)
  have k := one_le_pow₀ (show (1:ℝ) ≤ (h:ℝ)+1 by simp) (n:=3)
  have m := mul_le_mul_of_nonneg_right k
    (show (0:ℝ) ≤ (width L h:ℝ)*rate^h by positivity)
  linarith only [u,m,ShellSharp.heavy h (width L h)]

theorem fiber {h : ℕ} (a : ∀ z ∈ U, candidate L y z) :
    U.filter (fun z => Nat.log2 z = h) ⊆ Q3ShellCount.box h := by
  intro z hz
  obtain ⟨m,rfl⟩ := mem_filter.mp hz
  have w := (a z m).1
  have n : z ≠ 0 := by omega
  exact mem_Ico.mpr ⟨Nat.log2_self_le n,lt_of_not_ge (fun t =>
    ((Nat.le_log2 n).mpr t).not_gt (Nat.lt_succ_self _))⟩

theorem large (l : 64 ≤ L)
    (a : ∀ z ∈ U, candidate L y z) (b : ∀ z ∈ U, 2^L ≤ z) :
    (∑ z ∈ U, 1/(z:ℝ)) ≤ 55*((L:ℝ)+1)^3*(rate/2)^L*ShellSum.D := by
  have u : ∀ h ∈ U.image Nat.log2, L ≤ h := by
    intro h hh
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hh
    have w := (a z hz).1
    exact (Nat.le_log2 (by omega : z ≠ 0)).mpr (b z hz)
  have q := ShellSum.tail l (by norm_num [rate] : 0 ≤ rate/2) (by norm_num [rate]) u
  rw [←sum_fiberwise_of_maps_to (g:=Nat.log2) (t:=U.image Nat.log2)
    (fun z hz => mem_image_of_mem _ hz)]
  apply le_trans _ (le_trans (mul_le_mul_of_nonneg_left q (by norm_num : (0:ℝ) ≤ 11))
    (le_of_eq (by ring)))
  rw [mul_sum]
  apply sum_le_sum
  intro h _
  have d := fiber (h:=h) a
  apply le_trans (b:=∑ _z ∈ U.filter (fun z => Nat.log2 z = h), 1/(2:ℝ)^h)
  · refine sum_le_sum (fun z hz => one_div_le_one_div_of_le (by positivity) ?_)
    exact_mod_cast (mem_Ico.mp (d hz)).1
  rw [sum_const,nsmul_eq_mul]
  apply le_trans (mul_le_mul_of_nonneg_right (shell (by omega : 0<L) d
    (fun z hz => a z (mem_filter.mp hz).1)) (by positivity : (0:ℝ) ≤ 1/2^h))
  rw [div_pow]
  exact le_of_eq (by ring)

#print axioms count
#print axioms shell
#print axioms large
end ShellTarget
