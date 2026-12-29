import FloorZeroOne

/-! Exact variance decomposition by consecutive binary residues. -/
namespace FloorBits
open Finset Q3ShellCount
noncomputable section
variable {A F : Finset ℕ} {h r u i j : ℕ}

def col (A : Finset ℕ) (r u : ℕ) := A.filter fun b => b%2^r=u
def avg (A : Finset ℕ) (h r u : ℕ) := (col A r u).card/(2:ℝ)^(h-r)
def energy (A : Finset ℕ) (h r : ℕ) :=
  (∑ u ∈ range (2^r), (avg A h r u)^2)/(2:ℝ)^r
def B (A : Finset ℕ) (h r : ℕ) :=
  (∑ u ∈ range (2^r), (avg A h (r+1) u-avg A h (r+1) (u+2^r))^2)/(4*(2:ℝ)^r)

theorem split (A : Finset ℕ) (l : u<2^r) :
    (col A r u).card = (col A (r+1) u).card+(col A (r+1) (u+2^r)).card := by
  have e : col A r u = col A (r+1) u ∪ col A (r+1) (u+2^r) := by
    ext x
    simp only [col,mem_filter,mem_union]
    have p := Nat.mod_lt x (Nat.two_pow_pos (r+1))
    have q := Nat.mod_mod_of_dvd x (pow_dvd_pow 2 (Nat.le_succ r))
    constructor
    · rintro ⟨a,b⟩
      let y := x%2^(r+1)
      have g : y%2^r=u := q.trans b
      by_cases c : y<2^r
      · exact .inl ⟨a,(Nat.mod_eq_of_lt c).symm.trans g⟩
      have d : y-2^r<2^r := by unfold y at *;rw [pow_succ] at p;omega
      have m := Nat.add_mod_right (y-2^r) (2^r)
      rw [Nat.sub_add_cancel (le_of_not_gt c),g,Nat.mod_eq_of_lt d] at m
      exact .inr ⟨a,show y=u+2^r by omega⟩
    · rintro (⟨a,b⟩|⟨a,b⟩)
      · exact ⟨a,by rw [←q,b,Nat.mod_eq_of_lt l]⟩
      exact ⟨a,by rw [←q,b,Nat.add_mod_right,Nat.mod_eq_of_lt l]⟩
  rw [e,card_union_of_disjoint]
  apply disjoint_left.mpr
  intro x a b
  have t := (mem_filter.mp a).2
  have d := (mem_filter.mp b).2
  have := Nat.two_pow_pos r
  omega

theorem capacity (l : r≤h) (p : u<2^r) :
    (col (box h) r u).card=2^(h-r) := by
  induction l using Nat.decreasingInduction generalizing u with
  | self =>
    have e : col (box h) h u={2^h+u} := by
      ext x
      simp only [col,box,mem_filter,mem_Ico,mem_singleton,pow_succ]
      constructor
      · rintro ⟨⟨a,b⟩,c⟩
        have m := Nat.add_mod_right (x-2^h) (2^h)
        rw [Nat.sub_add_cancel a,c,Nat.mod_eq_of_lt (show x-2^h<2^h by omega)] at m
        omega
      rintro rfl
      exact ⟨by omega,by rw [Nat.add_comm,Nat.add_mod_right,Nat.mod_eq_of_lt p]⟩
    simp [e]
  | of_succ r l ih =>
    rw [split _ p,ih (by rw [pow_succ];omega),ih (by rw [pow_succ];omega),
      show h-r=h-(r+1)+1 by omega,pow_succ]
    omega

theorem partition (A : Finset ℕ) (r : ℕ) :
    ∑ u ∈ range (2^r), (col A r u).card=A.card :=
  (card_eq_sum_card_fiberwise (f:=fun b => b%2^r) (s:=A) (t:=range (2^r))
    (fun _ _ => mem_range.mpr (Nat.mod_lt _ (Nat.two_pow_pos _)))).symm

theorem mean (A : Finset ℕ) (l : r < h) (p : u < 2^r) :
    avg A h r u=(avg A h (r+1) u+avg A h (r+1) (u+2^r))/2 := by
  unfold avg
  rw [split _ p,Nat.cast_add,show h-r=h-(r+1)+1 by omega,pow_succ]
  ring

theorem bound (s : A ⊆ box h) (l : r≤h) (p : u < 2^r) : avg A h r u ≤ 1 := by
  rw [avg,div_le_one (by positivity)]
  exact_mod_cast (card_le_card (show col A r u ⊆ col (box h) r u from
    filter_subset_filter _ s)).trans (capacity l p).le

theorem level (A : Finset ℕ) (l : r < h) :
    B A h r = energy A h (r+1)-energy A h r := by
  unfold B energy
  rw [pow_succ (2:ℕ),mul_two,sum_range_add,pow_succ (2:ℝ),←sum_add_distrib,
    sum_div,sum_div,sum_div,←sum_sub_distrib]
  apply sum_congr rfl
  intro u hu
  rw [mean _ l (mem_range.mp hu),Nat.add_comm (2^r) u]
  ring

theorem segment (A : Finset ℕ) (l : i≤j) (q : j≤h) :
    ∑ r ∈ Ico i j, B A h r = energy A h j - energy A h i := by
  have e (n : ℕ) (p : n≤h) : ∑ r ∈ range n, B A h r = energy A h n-energy A h 0 := by
    rw [←sum_range_sub (energy A h)]
    exact sum_congr rfl (fun r hr => level A ((mem_range.mp hr).trans_le p))
  rw [sum_Ico_eq_sub _ l,e _ q,e _ (l.trans q)]
  ring

theorem top (s : A ⊆ box h) : energy A h h = A.card/(2:ℝ)^h := by
  unfold energy
  congr 1
  rw [←partition A h,Nat.cast_sum]
  apply sum_congr rfl
  intro u hu
  have c := (card_le_card (show col A h u ⊆ col (box h) h u from
    filter_subset_filter _ s)).trans (capacity (le_refl h) (mem_range.mp hu)).le
  simp only [Nat.sub_self,pow_zero] at c
  rcases (show (col A h u).card=0 ∨ (col A h u).card=1 by omega) with p|p <;> simp [avg,p]

theorem base (A : Finset ℕ) (h : ℕ) :
    energy A h 0=(A.card/(2:ℝ)^h)^2 := by
  simp [energy,avg,col,Nat.mod_one]

theorem total (s : A ⊆ box h) :
    ∑ r ∈ range h, B A h r = A.card/(2:ℝ)^h*(1-A.card/(2:ℝ)^h) := by
  rw [←Nat.Ico_zero_eq_range,segment _ (by omega) le_rfl,top s,base]
  ring

theorem difference (a : A ⊆ box h) (f : F ⊆ box h) (l : r≤h) :
    energy A h r - energy F h r ≤ 2*(A \ F).card/(2:ℝ)^h := by
  have term (u) (p : u<2^r) : (avg A h r u)^2-(avg F h r u)^2 ≤
      2*(col (A \ F) r u).card/(2:ℝ)^(h-r) := by
    have e : col A r u ⊆ col (A \ F) r u ∪ col F r u := by
      intro x hx
      obtain ⟨m,v⟩ := mem_filter.mp hx
      by_cases q : x ∈ F
      · exact mem_union.mpr (.inr (mem_filter.mpr ⟨q,v⟩))
      exact mem_union.mpr (.inl (mem_filter.mpr ⟨mem_sdiff.mpr ⟨m,q⟩,v⟩))
    have b : avg A h r u - avg F h r u ≤ (col (A \ F) r u).card/(2:ℝ)^(h-r) := by
      unfold avg
      rw [←sub_div]
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply sub_le_iff_le_add.mpr
      exact_mod_cast (card_le_card e).trans (card_union_le ..)
    rw [sq_sub_sq,mul_comm, mul_div_assoc,mul_comm (2:ℝ)]
    apply mul_le_mul b _ _ (by positivity)
    · linarith only [bound a l p,bound f l p]
    · unfold avg; positivity
  unfold energy
  rw [←sub_div,←sum_sub_distrib]
  apply le_trans (div_le_div_of_nonneg_right
    (sum_le_sum (s:=range (2^r)) fun u hu => term u (mem_range.mp hu)) (by positivity))
  rw [←sum_div,←mul_sum,←Nat.cast_sum,partition,div_div,←pow_add,Nat.sub_add_cancel l]

theorem stable (a : A ⊆ box h) (f : F ⊆ box h) (l : i≤j) (q : j≤h) :
    |(∑ r ∈ Ico i j, B A h r) - (∑ r ∈ Ico i j, B F h r)| ≤
      2*((A \ F).card+(F \ A).card:(ℝ))/(2:ℝ)^h := by
  rw [segment _ l q,segment _ l q,mul_add,add_div]
  apply abs_sub_le_iff.mpr
  constructor
  · linarith only [difference a f q,difference f a (l.trans q)]
  · linarith only [difference f a q,difference a f (l.trans q)]

#print axioms capacity
#print axioms level
#print axioms segment
#print axioms total
#print axioms stable
end
end FloorBits
