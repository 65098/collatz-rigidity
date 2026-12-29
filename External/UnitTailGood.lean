import UnitTailPrefix

/-! A positive finite word family surviving all prefix checks. -/
namespace UnitTail
open Finset Filter Topology Classical
noncomputable section

def good (B i : ℕ) : Finset (List ℕ) :=
  (cube i (3*i+B)).filter fun w =>
    ∀ j ≤ i, 19*j ≤ 10*((w.take j).sum+B) ∧ 10*(w.take j).sum ≤ 21*j + 10*B

theorem mem_good {B i : ℕ} {w : List ℕ} :
    w ∈ good B i ↔ w.length = i ∧ (∀ a ∈ w, 0<a) ∧
    ∀ j ≤ i, 19*j ≤ 10*((w.take j).sum+B) ∧ 10*(w.take j).sum ≤ 21*j + 10*B := by
  rw [good,mem_filter,mem_cube]
  constructor
  · rintro ⟨⟨l,p⟩,q⟩
    exact ⟨l,fun a ha => (p a ha).1,q⟩
  rintro ⟨l,p,q⟩
  have h := (q i le_rfl).2
  rw [←l,List.take_length] at h
  refine ⟨⟨l,fun a ha => ⟨p a ha,(digit_le ha).trans ?_⟩⟩,q⟩
  omega

theorem good_words (B i : ℕ) : words (good B i) i := by
  intro w hw
  obtain ⟨a,b,_⟩ := mem_good.mp hw
  exact ⟨a,b⟩

theorem bad_bound {A : Finset (List ℕ)} {i B : ℕ} (h : words A i)
    (u : ∀ w ∈ A, w ∉ good B i) :
    (∑ w ∈ A, (1/2:ℝ)^w.sum) ≤ 2*(40/41:ℝ)^B * 1000 := by
  have miss (w) (hw : w ∈ A) : ∃ j ≤ i,
      21*j + 10*B ≤ 10*(w.take j).sum ∨ 10*(w.take j).sum + 10*B ≤ 19*j := by
    by_contra! q
    obtain ⟨l,p⟩ := h w hw
    apply u w hw
    refine mem_good.mpr ⟨l,p,?_⟩
    intro j hj
    have := q j hj
    omega
  choose! f a b using miss
  rw [← sum_fiberwise_of_maps_to (g:=f) (t:=range (i+1))
    (fun w hw => mem_range.mpr (Nat.lt_succ_of_le (a w hw)))]
  apply le_trans _ (mul_le_mul_of_nonneg_left (geometric (i+1))
    (by positivity : (0:ℝ) ≤ 2*(40/41:ℝ)^B))
  rw [mul_sum]
  apply sum_le_sum
  intro j hj
  apply prefix_tail (i:=i) (fun w hw => h w (mem_filter.mp hw).1)
    (Nat.le_of_lt_succ (mem_range.mp hj))
  intro w hw
  obtain ⟨e,rfl⟩ := mem_filter.mp hw
  exact b w e

theorem good_mass (B i : ℕ) :
    1 - 2*(40/41:ℝ)^B * 1000 ≤ ∑ w ∈ good B i, (1/2:ℝ)^w.sum := by
  rw [sub_le_iff_le_add]
  apply le_of_tendsto (cube_limit i)
  filter_upwards with M
  have b := bad_bound (A:=cube i M \ good B i) (B:=B) (i:=i)
    (fun w hw => cube_words i M w (mem_sdiff.mp hw).1) (fun _ hw => (mem_sdiff.mp hw).2)
  have a := sum_le_sum_of_subset_of_nonneg (f:=fun w : List ℕ => (1/2:ℝ)^w.sum)
    (show cube i M ∩ good B i ⊆ good B i from inter_subset_right)
    (fun _ _ _ => by positivity)
  have z := sum_sdiff (f:=fun w : List ℕ => (1/2:ℝ)^w.sum)
    (show cube i M ∩ good B i ⊆ cube i M from inter_subset_left)
  rw [show cube i M \ (cube i M ∩ good B i) = cube i M \ good B i by ext; simp] at z
  exact z ▸ (add_le_add b a).trans_eq (add_comm ..)

theorem good_bound (i : ℕ) : 1/2 ≤ ∑ w ∈ good 500 i, (1/2:ℝ)^w.sum :=
  (show (1:ℝ)/2 ≤ 1-1/2 by norm_num).trans
    ((sub_le_sub_left cutoff 1).trans (good_mass 500 i))

theorem take_good {B i m : ℕ} {w : List ℕ} (hw : w ∈ good B i) (l : m ≤ i) :
    w.take m ∈ good B m := by
  obtain ⟨a,b,c⟩ := mem_good.mp hw
  refine mem_good.mpr ⟨List.length_take_of_le (by omega),fun x hx => b x (List.mem_of_mem_take hx),?_⟩
  intro j hj
  rw [List.take_take,min_eq_left hj]
  exact c j (hj.trans l)

theorem keep {B i h : ℕ} (l : h ≤ i) :
    ∀ a ∈ good B (i-h), ∀ w ∈ center (h+1),
      a ++ w.take h ∈ good B i → a ++ w ∈ good B (i+1) := by
  intro a ha w hw hpre
  obtain ⟨la,pa,ba⟩ := mem_good.mp ha
  obtain ⟨lw,pw,low,hi⟩ := mem_center.mp hw
  have L : (a++w).length=i+1 := by rw[List.length_append,la,lw]; omega
  refine mem_good.mpr ⟨L, ?_, ?_⟩
  · intro x hx
    exact (List.mem_append.mp hx).elim (pa x) (pw x)
  intro j hj
  by_cases small : j ≤ i
  · have u := (mem_good.mp hpre).2.2 j small
    have split : (a ++ w).take i = a ++ w.take h := by
      rw [show i=a.length+h by omega, List.take_length_add_append]
    rw [←split, List.take_take,min_eq_left small] at u
    exact u
  · have u := ba (i-h) le_rfl
    rw [←la,List.take_length] at u
    rw [show j=i+1 by omega,←L,List.take_length,List.sum_append]
    omega

#print axioms take_good
#print axioms keep
#print axioms mem_good
#print axioms bad_bound
#print axioms good_mass
#print axioms good_bound
end
end UnitTail
