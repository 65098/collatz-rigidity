import FloorWalsh

/-! Each binary-residue increment is exactly the Walsh band whose
highest occupied bit is the new bit. -/
namespace FloorWalsh
open Finset FloorBlocks FloorBitsPrefix Q3ShellCount
noncomputable section
variable {h s r : ℕ} {A : Finset ℕ}

def coeff (f : ℕ → ℝ) (h k : ℕ) := hat h (fun i => f (2^h+i)) k

theorem cumulative (f : ℕ → ℝ) (l : s≤h) :
    ∑ k ∈ range (2^s), (coeff f h k)^2 =
      (∑ j ∈ range (2^s), (avg f h s j)^2)/(2:ℝ)^s := by
  trans ∑ k ∈ range (2^s), (hat s (col f h s) k)^2
  · apply sum_congr rfl
    intro k hk
    have e := flatten f l (Nat.two_pow_pos _) (mem_range.mp hk)
    rw [mul_zero,zero_add,col_zero] at e
    rw [coeff,e]
  rw [parseval]
  exact FloorBlocks.congr fun _ p => congrArg (fun x : ℝ => x^2) (column f l p)

theorem cumulative_bit (a : A ⊆ box h) (l : s≤h) :
    ∑ k ∈ range (2^s), (coeff (bit A) h k)^2 = FloorBits.energy A h s := by
  rw [cumulative _ l]
  simp only [avg_bit a,FloorBits.energy]

theorem segment (a : A ⊆ box h) (p : r≤s) (l : s≤h) :
    ∑ k ∈ Ico (2^r) (2^s), (coeff (bit A) h k)^2 =
      ∑ i ∈ Ico r s, FloorBits.B A h i := by
  rw [sum_Ico_eq_sub _ (Nat.pow_le_pow_right (by decide : 0<2) p),cumulative_bit a l,
    cumulative_bit a (p.trans l),FloorBits.segment _ p l]

theorem band_bit (a : A ⊆ box h) (l : r<h) :
    ∑ k ∈ Ico (2^r) (2^(r+1)), (coeff (bit A) h k)^2 = FloorBits.B A h r := by
  simpa using segment a (Nat.le_succ r) l

theorem mean_pair (f : ℕ → ℝ) (l : r<h) {j : ℕ} (p : j<2^r) :
    avg f h r j = (avg f h (r+1) j + avg f h (r+1) (j+2^r))/2 := by
  have e : FloorBits.col (box h) r j =
      FloorBits.col (box h) (r+1) j ∪ FloorBits.col (box h) (r+1) (j+2^r) := by
    symm
    have d : Disjoint (FloorBits.col (box h) (r+1) j) (FloorBits.col (box h) (r+1) (j+2^r)) := by
      apply disjoint_left.mpr
      intro x a b
      have := Nat.two_pow_pos r
      have := (mem_filter.mp a).2
      have := (mem_filter.mp b).2
      omega
    apply eq_of_subset_of_card_le
    · intro x hx
      have u := Nat.mod_mod_of_dvd x (pow_dvd_pow 2 (Nat.le_succ r))
      rcases mem_union.mp hx with h|h
      · obtain ⟨m,n⟩ := mem_filter.mp h
        exact mem_filter.mpr ⟨m,by rw [←u,n,Nat.mod_eq_of_lt p]⟩
      obtain ⟨m,n⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨m,by rw [←u,n,Nat.add_mod_right,Nat.mod_eq_of_lt p]⟩
    rw [card_union_of_disjoint d,FloorBits.split _ p]
  unfold avg
  rw [e,sum_union,show h-r=h-(r+1)+1 by omega,pow_succ]
  · ring
  apply disjoint_left.mpr
  intro x a b
  have p₁ := Nat.two_pow_pos r
  have u := (mem_filter.mp a).2
  have v := (mem_filter.mp b).2
  omega

theorem band (f : ℕ → ℝ) (l : r<h) :
    ∑ k ∈ Ico (2^r) (2^(r+1)), (coeff f h k)^2 = B f h r := by
  rw [sum_Ico_eq_sub _ (Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_succ r)),
    cumulative f l,cumulative f l.le,B,pow_succ (2:ℕ),mul_two,sum_range_add,
    pow_succ (2:ℝ),←sum_add_distrib,sum_div,sum_div,sum_div,←sum_sub_distrib]
  apply sum_congr rfl
  intro j hj
  rw [mean_pair f l (mem_range.mp hj),Nat.add_comm (2^r) j]
  ring

theorem inner (s : ℕ) (f g : ℕ → ℝ) :
    ∑ k ∈ range (2^s), hat s f k * hat s g k = μ s (fun i => f i * g i) := by
  have e (k : ℕ) : hat s (fun i => f i + g i) k = hat s f k + hat s g k := by
    unfold hat
    simp_rw [mul_add]
    rw [FloorBlocks.add]
  have t := parseval s (fun i => f i+g i)
  have sq (x y : ℝ) : (x+y)^2=x^2+y^2+2*(x*y) := by ring
  simp_rw [e,sq] at t
  rw [sum_add_distrib,sum_add_distrib,←mul_sum,parseval,parseval,
    FloorBlocks.add,FloorBlocks.add,FloorBlocks.mul] at t
  linarith only [t]

theorem symmetric (s k i : ℕ) : sign s k i=sign s i k := by
  induction s generalizing k i with
  | zero => rfl
  | succ s ih => rw [sign,sign,ih]; simp only [or_comm]

def point (a x : ℕ) : ℝ := if x=a then 1 else 0

theorem point_hat {a : ℕ} (l : a<2^s) (k : ℕ) :
    hat s (point a) k = sign s a k/(2:ℝ)^s := by
  rw [hat,μ,sum_eq_single_of_mem a (mem_range.mpr l)]
  · simp [point,symmetric s k a]
  intro i _ n
  simp [point,n]

theorem orthogonal {a b : ℕ} (l : a<2^s) (p : b<2^s) :
    μ s (fun i => sign s a i * sign s b i) = if a=b then 1 else 0 := by
  have e := inner s (point a) (point b)
  simp_rw [point_hat l,point_hat p,div_mul_div_comm] at e
  have q : μ s (fun i => point a i * point b i) = point a a * point b a / (2:ℝ)^s := by
    rw [μ,sum_eq_single_of_mem a (mem_range.mpr l)]
    intro i _ h
    simp [point,h]
  rw [←sum_div,q] at e
  · rw [μ]
    rw [div_eq_div_iff (by positivity) (by positivity)] at e
    apply (div_eq_iff (by positivity)).mpr
    have t : point a a = 1 := if_pos rfl
    rw [t,one_mul] at e
    apply mul_right_cancel₀ (by positivity : (2:ℝ)^s≠0)
    rw [e,point,mul_assoc]


theorem inversion (f : ℕ → ℝ) {i : ℕ} (l : i < 2^s) :
    ∑ k ∈ range (2^s), sign s k i * hat s f k = f i := by
  have e := inner s (point i) f
  have q : μ s (fun j => point i j * f j) = f i/(2:ℝ)^s := by
    rw [μ,sum_eq_single_of_mem i (mem_range.mpr l)]
    · simp [point]
    intro j _ n
    simp [point,n]
  simp_rw [point_hat l,div_mul_eq_mul_div,symmetric s i] at e
  rw [←sum_div,q] at e
  exact (div_left_inj' (by positivity : (2:ℝ)^s≠0)).mp e

#print axioms cumulative
#print axioms segment
#print axioms band
#print axioms inner
#print axioms orthogonal
#print axioms inversion
end
end FloorWalsh
