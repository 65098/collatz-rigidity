import FloorBitsPrefix

/-! Exact second moments from equal-width blocks. The hypotheses about
distinct blocks below are supplied by the caller. -/
namespace FloorTopLaw
open Finset Filter Topology Q3ShellCount FloorBitsPrefix
noncomputable section

def value (A : Finset ℕ) (h d i t : ℕ) : ℝ :=
  bit A ((2^d+i)*2^(h-d)+t)

def avg (A : Finset ℕ) (h d i : ℕ) : ℝ :=
  (∑ t ∈ range (2^(h-d)), value A h d i t)/(2:ℝ)^(h-d)

def pair (A : Finset ℕ) (h d i j : ℕ) : ℝ :=
  (∑ t ∈ range (2^(h-d)), value A h d i t * value A h d j t)/(2:ℝ)^(h-d)

def variance (A : Finset ℕ) (h d : ℕ) : ℝ :=
  FloorBits.energy A h (h-d) - FloorBits.energy A h 0

def Law (A : ℕ → Finset ℕ) (d : ℕ) (p : ℝ) : Prop :=
  (∀ i < 2^d, Tendsto (fun h => avg (A h) h d i) atTop (𝓝 p)) ∧
  (∀ i < 2^d, ∀ j < 2^d, i ≠ j →
    Tendsto (fun h => pair (A h) h d i j) atTop (𝓝 (p^2)))

variable {h d i j t : ℕ} {S : Finset ℕ} {A : ℕ → Finset ℕ} {p : ℝ}

theorem diagonal (S : Finset ℕ) (h d i : ℕ) : pair S h d i i = avg S h d i := by
  unfold pair avg
  congr 1
  apply sum_congr rfl
  intro t _
  unfold value bit
  split <;> simp

theorem column (a : S ⊆ box h) (l : d≤h) (u : t < 2^(h-d)) :
    FloorBits.avg S h (h-d) t = (∑ i ∈ range (2^d), value S h d i t)/(2:ℝ)^d := by
  rw [←avg_bit a,FloorBitsPrefix.prefix _ (Nat.sub_le ..) u,
    show h-(h-d)=d by omega,sum_Ico_eq_sum_range,show 2*2^d-2^d=2^d by omega]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [value,Nat.add_comm t,mul_comm (2^(h-d))]

theorem mean (a : S ⊆ box h) (l : d≤h) :
    (S.card:ℝ)/2^h = (∑ i ∈ range (2^d), avg S h d i)/(2:ℝ)^d := by
  have e : (∑ t ∈ range (2^(h-d)), FloorBits.avg S h (h-d) t)/(2:ℝ)^(h-d) =
      (S.card:ℝ)/2^h := by
    unfold FloorBits.avg
    rw [←sum_div,←Nat.cast_sum,FloorBits.partition,div_div,←pow_add,Nat.sub_add_cancel (Nat.sub_le ..)]
  rw [←e]
  have y := sum_congr (s₁:=range (2^(h-d))) rfl (fun _ ht => column a l (mem_range.mp ht))
  rw [y,←sum_div,sum_comm]
  unfold avg
  rw [←sum_div,div_div,div_div,mul_comm ((2:ℝ)^d)]

theorem second (a : S ⊆ box h) (l : d≤h) :
    FloorBits.energy S h (h-d) =
      (∑ i ∈ range (2^d), ∑ j ∈ range (2^d), pair S h d i j)/((2:ℝ)^d)^2 := by
  have y (t) (ht : t ∈ range (2^(h-d))) :
      (FloorBits.avg S h (h-d) t)^2 =
      (∑ i ∈ range (2^d), ∑ j ∈ range (2^d), value S h d i t * value S h d j t) /
        ((2:ℝ)^d)^2 := by
    rw [column a l (mem_range.mp ht),div_pow,sq,sum_mul]
    simp_rw [mul_sum]
  rw [FloorBits.energy,sum_congr rfl y,←sum_div,sum_comm,div_div,mul_comm (((2:ℝ)^d)^2)]
  unfold pair
  simp_rw [←sum_div]
  rw [div_div]
  congr 1
  exact sum_congr rfl fun _ _ => sum_comm

theorem meanLimit (a : ∀ h, A h ⊆ box h) (q : Law A d p) :
    Tendsto (fun h => ((A h).card:ℝ)/2^h) atTop (𝓝 p) := by
  have v := (tendsto_finset_sum (range (2^d)) (f:=fun i h => avg (A h) h d i)
    (fun _ hi => q.1 _ (mem_range.mp hi))).div_const ((2:ℝ)^d)
  have e : (∑ _i ∈ range (2^d), p)/(2:ℝ)^d = p := by
    rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
    field_simp
  rw [e] at v
  apply v.congr'
  filter_upwards [eventually_ge_atTop d] with h t
  exact (mean (a h) t).symm

def kernel (p : ℝ) (i j : ℕ) := p^2 + if j=i then p*(1-p) else 0

theorem pairLimit (q : Law A d p) (u : i < 2^d) (v : j < 2^d) :
    Tendsto (fun h => pair (A h) h d i j) atTop (𝓝 (kernel p i j)) := by
  by_cases e : j=i
  · subst j
    simp only [diagonal,kernel,if_true,show p^2+p*(1-p)=p by ring]
    exact q.1 _ u
  simpa only [kernel,if_neg e,add_zero] using q.2 i u j v (Ne.symm e)

theorem kernelSum (p : ℝ) (d : ℕ) :
    (∑ i ∈ range (2^d), ∑ j ∈ range (2^d), kernel p i j)/((2:ℝ)^d)^2 =
      p^2 + p*(1-p)/2^d := by
  have w (i) (u : i ∈ range (2^d)) :
      (∑ j ∈ range (2^d), kernel p i j) = (2:ℝ)^d*p^2 + p*(1-p) := by
    simp [kernel,sum_add_distrib,u]
  rw [sum_congr rfl w,sum_const,card_range,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
  field_simp

theorem secondLimit (a : ∀ h, A h ⊆ box h) (q : Law A d p) :
    Tendsto (fun h => FloorBits.energy (A h) h (h-d)) atTop (𝓝 (p^2+p*(1-p)/2^d)) := by
  have w (i) (hi : i ∈ range (2^d)) :=
    tendsto_finset_sum (range (2^d)) (f:=fun j h => pair (A h) h d i j)
      (fun _ hj => pairLimit q (mem_range.mp hi) (mem_range.mp hj))
  have u := (tendsto_finset_sum _ w).div_const (((2:ℝ)^d)^2)
  rw [kernelSum] at u
  apply u.congr'
  filter_upwards [eventually_ge_atTop d] with h t
  exact (second (a h) t).symm

theorem varianceLimit (a : ∀ h, A h ⊆ box h) (q : Law A d p) :
    Tendsto (fun h => variance (A h) h d) atTop (𝓝 (p*(1-p)/2^d)) := by
  have v := (secondLimit a q).sub ((meanLimit a q).pow 2)
  rw [add_sub_cancel_left] at v
  simpa only [variance,FloorBits.base] using v

theorem truncated (a : ∀ h, A h ⊆ box h) (q : Law A d p) :
    Tendsto (fun h => ∑ r ∈ range (h-d), FloorBits.B (A h) h r)
      atTop (𝓝 (p*(1-p)/2^d)) := by
  apply (varianceLimit a q).congr'
  filter_upwards with h
  rw [←Nat.Ico_zero_eq_range,FloorBits.segment _ (Nat.zero_le _) (Nat.sub_le h d),variance]

theorem level (a : ∀ h, A h ⊆ box h) (q : Law A d p) (w : Law A (d+1) p) :
    Tendsto (fun h => FloorBits.B (A h) h (h-1-d))
      atTop (𝓝 (p*(1-p)/2^(d+1))) := by
  have v := (varianceLimit a q).sub (varianceLimit a w)
  rw [show p*(1-p)/2^d-p*(1-p)/2^(d+1)=p*(1-p)/2^(d+1) by rw [pow_succ];ring] at v
  apply v.congr'
  filter_upwards [eventually_ge_atTop (d+1)] with h t
  rw [FloorBits.level _ (by omega : h-1-d<h),variance,variance,
    show h-1-d+1=h-d by omega,show h-1-d=h-(d+1) by omega]
  ring

#print axioms mean
#print axioms second
#print axioms varianceLimit
#print axioms truncated
#print axioms level
end
end FloorTopLaw
