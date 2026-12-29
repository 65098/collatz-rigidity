import FloorBitsPrefix

/-! Two-block variance decomposition on a full dyadic rectangle.
Rows index high bits, columns index low bits. -/
namespace FloorBlocks
open Finset Q3ShellCount FloorBitsPrefix
noncomputable section
variable {h s : ℕ} {A : Finset ℕ}

def μ (s : ℕ) (f : ℕ → ℝ) := (∑ j ∈ range (2^s), f j)/(2:ℝ)^s

theorem const (s : ℕ) (c : ℝ) : μ s (fun _ => c) = c := by
  rw [μ,sum_const,card_range,nsmul_eq_mul]
  push_cast
  field_simp

theorem add (s : ℕ) (f g : ℕ → ℝ) :
    μ s (fun i => f i+g i) = μ s f + μ s g := by
  rw [μ,μ,μ,sum_add_distrib,add_div]

theorem sub (s : ℕ) (f g : ℕ → ℝ) :
    μ s (fun i => f i-g i) = μ s f - μ s g := by
  rw [μ,μ,μ,sum_sub_distrib,sub_div]

theorem mul (s : ℕ) (c : ℝ) (f : ℕ → ℝ) :
    μ s (fun i => c*f i) = c*μ s f := by
  rw [μ,μ,←mul_sum,mul_div_assoc]

theorem comm (a b : ℕ) (f : ℕ → ℕ → ℝ) :
    μ a (fun i => μ b (f i)) = μ b (fun j => μ a (fun i => f i j)) := by
  unfold μ
  rw [←sum_div,←sum_div,sum_comm,div_div,div_div,mul_comm]

theorem congr {s : ℕ} {f g : ℕ → ℝ} (e : ∀ i < 2^s, f i=g i) :
    μ s f = μ s g := by
  unfold μ
  exact congrArg (fun x => x/(2:ℝ)^s) (sum_congr rfl (fun i hi => e i (mem_range.mp hi)))

theorem center (s : ℕ) (f : ℕ → ℝ) (c : ℝ) :
    μ s (fun i => (f i-c)^2)=μ s (fun i => (f i)^2)-2*c*μ s f+c^2 := by
  simp_rw [show ∀ i, (f i-c)^2=(f i)^2-2*c*f i+c^2 by intro;ring]
  rw [add,sub,mul,const]

def grid (f : ℕ → ℝ) (h s i j : ℕ) := f (2^h+i*2^s+j)
def row (f : ℕ → ℝ) (h s i : ℕ) := μ s (grid f h s i)
def col (f : ℕ → ℝ) (h s j : ℕ) := μ (h-s) (fun i => grid f h s i j)
def mean (f : ℕ → ℝ) (h s : ℕ) := μ (h-s) (row f h s)

def V (f : ℕ → ℝ) (h s : ℕ) :=
  μ (h-s) (fun i => μ s (fun j => (grid f h s i j-mean f h s)^2))
def L (f : ℕ → ℝ) (h s : ℕ) :=
  μ s (fun j => (col f h s j-mean f h s)^2)
def U (f : ℕ → ℝ) (h s : ℕ) :=
  μ (h-s) (fun i => (row f h s i-mean f h s)^2)
def W (f : ℕ → ℝ) (h s : ℕ) :=
  μ (h-s) (fun i => μ s (fun j =>
    (grid f h s i j-row f h s i-col f h s j+mean f h s)^2))

theorem var (s : ℕ) (f : ℕ → ℝ) (c : ℝ) :
    μ s (fun i => (f i-c)^2)=(μ s f-c)^2 + μ s (fun i => (f i-μ s f)^2) := by
  rw [center,center];ring

theorem split (f : ℕ → ℝ) (h s : ℕ) :
    V f h s = L f h s + U f h s + W f h s := by
  let g := fun i j => grid f h s i j-row f h s i
  have e (i) : μ s (fun j => (grid f h s i j-mean f h s)^2) =
      (row f h s i-mean f h s)^2 + μ s (fun j => (g i j)^2) := var s (grid f h s i) _
  have d (j) : μ (h-s) (fun i => g i j)=col f h s j-mean f h s := sub ..
  have q (j) : μ (h-s) (fun i => (g i j)^2) =
      (col f h s j-mean f h s)^2 +
        μ (h-s) (fun i => (g i j-col f h s j+mean f h s)^2) := by
    have b := var (h-s) (fun i => g i j) 0
    simp only [sub_zero,d,show ∀ x y z : ℝ, x-(y-z)=x-y+z by intros;ring] at b
    exact b
  unfold V
  simp_rw [e]
  rw [add,comm (h-s) s (fun i j => (g i j)^2)]
  simp_rw [q]
  rw [add,←comm (h-s) s (fun i j => (g i j-col f h s j+mean f h s)^2)]
  change U f h s + (L f h s + W f h s) = _
  ring

theorem column (f : ℕ → ℝ) (l : s≤h) {j : ℕ} (p : j<2^s) :
    col f h s j = avg f h s j := by
  rw [FloorBitsPrefix.prefix f l p,sum_Ico_eq_sum_range,
    show 2*2^(h-s)-2^(h-s)=2^(h-s) by omega,col,μ]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [grid,mul_add,←pow_add,Nat.add_sub_of_le l]
  ring_nf

theorem mean_col (f : ℕ → ℝ) (h s : ℕ) : mean f h s = μ s (col f h s) :=
  comm _ _ (grid f h s)

theorem shell (f : ℕ → ℝ) (l : s≤h) :
    mean f h s=(∑ x ∈ box h, f x)/(2:ℝ)^h := by
  rw [mean_col,congr (g:=avg f h s) (fun _ p => column f l p)]
  unfold μ avg FloorBits.col
  rw [←sum_div,div_div,←pow_add,Nat.sub_add_cancel l,
    sum_fiberwise_of_maps_to (g:=fun x => x%2^s) (t:= range (2^s))
      (fun x _ => mem_range.mpr (Nat.mod_lt _ (Nat.two_pow_pos _)))]

theorem shellV (f : ℕ → ℝ) (l : s≤h) :
    V f h s=(∑ x ∈ box h, (f x-mean f h s)^2)/(2:ℝ)^h :=
  shell (fun x => (f x-mean f h s)^2) l

theorem mean_bit (a : A ⊆ box h) (l : s≤h) :
    mean (bit A) h s = A.card/(2:ℝ)^h := by
  have e : (box h).filter (· ∈ A) = A := by
    ext x
    simp only [mem_filter,and_iff_right_iff_imp]
    exact fun hx => a hx
  rw [shell _ l]
  unfold bit
  rw [←sum_filter,e,sum_const,nsmul_eq_mul,mul_one]

theorem low (a : A ⊆ box h) (l : s≤h) :
    L (bit A) h s = ∑ r ∈ range s, FloorBits.B A h r := by
  have e : μ s (fun i => (col (bit A) h s i)^2)=FloorBits.energy A h s := by
    apply congr
    intro i p
    rw [column _ l p,avg_bit a]
  rw [L,center,e,←mean_col,mean_bit a l,←Nat.Ico_zero_eq_range,
    FloorBits.segment A (by omega) l,FloorBits.base]
  ring

theorem full (a : A ⊆ box h) (l : s≤h) :
    V (bit A) h s = A.card/(2:ℝ)^h*(1-A.card/(2:ℝ)^h) := by
  have e (i) : μ s (fun j => (grid (bit A) h s i j-mean (bit A) h s)^2) =
      row (bit A) h s i - 2*mean (bit A) h s*row (bit A) h s i+(mean (bit A) h s)^2 := by
    rw [center s (grid (bit A) h s i)]
    have q (j) : (grid (bit A) h s i j)^2 = grid (bit A) h s i j := by
      unfold grid bit
      split <;> norm_num
    simp_rw [q]
    rfl
  unfold V
  simp_rw [e]
  rw [add,sub,mul,const]
  change mean (bit A) h s-2*mean (bit A) h s*mean (bit A) h s + (mean (bit A) h s)^2 = _
  rw [mean_bit a l]
  ring

theorem tail (a : A ⊆ box h) (l : s≤h) :
    ∑ r ∈ Ico s h, FloorBits.B A h r = U (bit A) h s + W (bit A) h s := by
  have e := split (bit A) h s
  rw [full a l,←FloorBits.total a,low a l] at e
  rw [sum_Ico_eq_sub _ l,e]
  ring

#print axioms split
#print axioms column
#print axioms shellV
#print axioms low
#print axioms full
#print axioms tail
end
end FloorBlocks
