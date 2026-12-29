import RecordEarly
import RecordShort

/-! Pull back the complete shell endpoint, retaining the actual entrance
time and number of odd steps as two extra indices. -/
namespace ShellPull
open Finset CrossScale Clock24 RecordShort Q3ShellCount
noncomputable section
open scoped Classical
variable {x z t h r A : ℕ} {U : Finset ℕ}

def onOrbit (x y : ℕ) : Prop := ∃ j, run x j = y

theorem later (p : r ≤ h) (a : onOrbit x (run z r)) :
    onOrbit x (run z h) := by
  obtain ⟨i,e⟩ := a
  exact ⟨i+(h-r),by rw [shifted,e,←shifted,Nat.add_sub_of_le p]⟩

theorem recover (g : Function.Injective (run x)) (p : r ≤ h)
    (a : onOrbit x (run z r)) (b : onOrbit x (run t r)) (e : run z h=run t h) :
    run z r=run t r := by
  obtain ⟨i,u⟩ := a
  obtain ⟨j,v⟩ := b
  have d : run x (i+(h-r)) = run x (j+(h-r)) := by
    rw [shifted,shifted x j,u,v,←shifted,←shifted,Nat.add_sub_of_le p,e]
  have l := Nat.add_right_cancel (g d)
  exact u.symm.trans (l.symm ▸ v)

theorem fiber (g : Function.Injective (run x)) (p : r ≤ h) {q y : ℕ}
    (a : ∀ z ∈ U, bounded z r A ∧ onOrbit x (run z r) ∧ odds z r=q ∧ run z h=y) :
    U.card ≤ h*A+1 := by
  rcases U.eq_empty_or_nonempty with e|⟨t,ht⟩
  · simp [e]
  obtain ⟨_,b,_,u⟩ := a t ht
  apply RecordShort.count (r:=r) (q:=q) (y:=run t r) p
  intro z hz
  obtain ⟨s,d,f,e⟩ := a z hz
  exact ⟨s,f,recover g p d b (e.trans u.symm)⟩

theorem count (g : Function.Injective (run x))
    (a : ∀ z ∈ U, ∃ r ≤ h, bounded z r A ∧ onOrbit x (run z r)) :
    U.card ≤ (h+1)^2 * (U.image (dest h)).card * (h*A+1) := by
  choose! j l b e using a
  let key := fun z => ((j z,odds z (j z)),dest h z)
  let P := (range (h+1) ×ˢ range (h+1)) ×ˢ U.image (dest h)
  have m : Set.MapsTo key U P := by
    intro z hz
    have u := l z hz
    have v := length z (j z)
    exact mem_product.mpr ⟨mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le u),
      mem_range.mpr (Nat.lt_succ_of_le (v.trans u))⟩,mem_image_of_mem _ hz⟩
  rw [card_eq_sum_card_fiberwise m]
  apply le_trans (b:=∑ _k ∈ P, (h*A+1))
  · apply sum_le_sum
    rintro ⟨⟨r,q⟩,y⟩ hk
    have p := Nat.le_of_lt_succ (mem_range.mp (mem_product.mp (mem_product.mp hk).1).1)
    apply fiber (x:=x) (q:=q) (y:=y) g p
    intro z hz
    obtain ⟨u,w⟩ := mem_filter.mp hz
    simp only [key,Prod.mk.injEq] at w
    obtain ⟨⟨rfl,rfl⟩,rfl⟩ := w
    exact ⟨b z u,e z u,rfl,rfl⟩
  simp [P,pow_two]

theorem low (g : Function.Injective (run x)) (b : U ⊆ box h)
    (a : ∀ z ∈ U, ∃ r ≤ h, bounded z r A ∧ onOrbit x (run z r))
    (p : ∀ z ∈ U, 3^odds z h ≤ 2^h) :
    U.card ≤ (h+1)^2 * (RecordEarly.spine x (h+1)).card * (h*A+1) := by
  apply (count g a).trans
  apply Nat.mul_le_mul_right
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro y hy
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
  obtain ⟨r,l,_,t⟩ := a z hz
  obtain ⟨i,d⟩ := later l t
  have u : 0<z := lt_of_lt_of_le (by positivity) (mem_Ico.mp (b hz)).1
  have k := (Q3ShellCount.top (b hz)).trans_le (Nat.mul_le_mul_left 2 (p z hz))
  rw [←pow_succ'] at k
  exact mem_filter.mpr ⟨mem_Ico.mpr ⟨Q1SparseRun.positive z u _,k⟩,i,d.symm⟩

def heavy (h A : ℕ) := (box h).filter (fun z => 2^h ≤ A * 3^odds z h)

theorem shell (g : Function.Injective (run x)) (b : U ⊆ box h) (p : 1 ≤ A)
    (a : ∀ z ∈ U, ∃ r, bounded z r A ∧ onOrbit x (run z r)) :
    U.card ≤ (heavy h A).card + (h+1)^2 * (RecordEarly.spine x (h+1)).card * (h*A+1) := by
  let V := U \ heavy h A
  have d (z) (hz : z ∈ V) : A * 3^odds z h < 2^h :=
    lt_of_not_ge (fun e => (mem_sdiff.mp hz).2 (mem_filter.mpr ⟨b (mem_sdiff.mp hz).1,e⟩))
  have l : ∀ z ∈ V, ∃ r ≤ h, bounded z r A ∧ onOrbit x (run z r) := by
    intro z hz
    obtain ⟨r,t,u⟩ := a z (mem_sdiff.mp hz).1
    exact ⟨r,le_of_not_gt (fun e => (d z hz).not_ge (t h e.le)),t,u⟩
  have L := low g (sdiff_subset.trans b) l (fun z hz =>
    (Nat.le_mul_of_pos_left _ p).trans (d z hz).le)
  have u : U ⊆ heavy h A ∪ V := by
    intro z hz
    by_cases e : z ∈ heavy h A
    · exact mem_union_left _ e
    exact mem_union_right _ (mem_sdiff.mpr ⟨hz,e⟩)
  exact (card_le_card u).trans ((card_union_le ..).trans (Nat.add_le_add_left L _))

#print axioms fiber
#print axioms count
#print axioms low
#print axioms shell
end
end ShellPull

