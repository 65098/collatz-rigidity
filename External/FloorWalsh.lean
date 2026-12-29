import FloorBlocks

/-! Real Walsh coefficients in natural binary order, split at the highest bit.
The transform is normalized by the uniform probability on each block. -/
namespace FloorWalsh
open Finset FloorBlocks
noncomputable section

def sign : ℕ → ℕ → ℕ → ℝ
  | 0, _, _ => 1
  | s+1, k, i => sign s (k%2^s) (i%2^s) *
      (if k<2^s ∨ i<2^s then 1 else -1)

def hat (s : ℕ) (f : ℕ → ℝ) (k : ℕ) :=
  μ s (fun i => sign s k i * f i)

theorem zero (s : ℕ) (f : ℕ → ℝ) : hat s f 0 = μ s f := by
  have e (s i : ℕ) : sign s 0 i = 1 := by
    induction s generalizing i with
    | zero => rfl
    | succ s ih => simp [sign,ih]
  simp only [hat,e,one_mul]

theorem halves (s : ℕ) (f : ℕ → ℝ) :
    μ (s+1) f = (μ s f + μ s (fun i => f (2^s+i)))/2 := by
  unfold μ
  rw [pow_succ (2:ℕ),mul_two,sum_range_add,pow_succ (2:ℝ)]
  ring

theorem lower (s : ℕ) (f : ℕ → ℝ) {k : ℕ} (p : k<2^s) :
    hat (s+1) f k = (hat s f k + hat s (fun i => f (2^s+i)) k)/2 := by
  unfold hat
  rw [halves]
  congr 2
  · apply FloorBlocks.congr
    intro i hi
    simp [sign,p,Nat.mod_eq_of_lt p,Nat.mod_eq_of_lt hi]
  · apply FloorBlocks.congr
    intro i hi
    simp [sign,p,Nat.mod_eq_of_lt p,Nat.mod_eq_of_lt hi]

theorem upper (s : ℕ) (f : ℕ → ℝ) {k : ℕ} (p : k<2^s) :
    hat (s+1) f (2^s+k) = (hat s f k - hat s (fun i => f (2^s+i)) k)/2 := by
  unfold hat
  rw [halves,sub_eq_add_neg,←neg_one_mul (μ _ _),←FloorBlocks.mul]
  congr 2
  · apply FloorBlocks.congr
    intro i hi
    simp [sign,hi,Nat.mod_eq_of_lt p,Nat.mod_eq_of_lt hi]
  · apply FloorBlocks.congr
    intro i hi
    simp [sign,not_lt.mpr (Nat.le_add_right (2^s) k),
      not_lt.mpr (Nat.le_add_right (2^s) i),Nat.mod_eq_of_lt p,Nat.mod_eq_of_lt hi]

theorem parseval (s : ℕ) (f : ℕ → ℝ) :
    ∑ k ∈ range (2^s), (hat s f k)^2 = μ s (fun i => (f i)^2) := by
  induction s generalizing f with
  | zero => simp [hat,μ,sign]
  | succ s ih =>
    rw [pow_succ (2:ℕ),mul_two,sum_range_add,←sum_add_distrib,halves,
      ←ih f,←ih (fun i => f (2^s+i)),←sum_add_distrib,sum_div]
    apply sum_congr rfl
    intro k hk
    rw [lower _ _ (mem_range.mp hk),upper _ _ (mem_range.mp hk)]
    ring

def nz (s : ℕ) := (range (2^s)).erase 0

theorem peel (s : ℕ) (g : ℕ → ℝ) :
    ∑ i ∈ range (2^s), g i = g 0 + ∑ i ∈ nz s, g i :=
  (add_sum_erase _ _ (mem_range.mpr (Nat.two_pow_pos s))).symm

theorem variance (s : ℕ) (f : ℕ → ℝ) :
    ∑ k ∈ nz s, (hat s f k)^2 = μ s (fun i => (f i-μ s f)^2) := by
  have p := parseval s f
  rw [peel,zero] at p
  rw [center]
  linarith only [p]

def pair (f : ℕ → ℝ) (h s a b : ℕ) :=
  hat (h-s) (fun i => hat s (grid f h s i) b) a

theorem row_zero (f : ℕ → ℝ) (h s a : ℕ) :
    pair f h s a 0 = hat (h-s) (row f h s) a := by
  simp only [pair,zero]
  rfl

theorem col_zero (f : ℕ → ℝ) (h s b : ℕ) :
    pair f h s 0 b = hat s (col f h s) b := by
  rw [pair,zero]
  unfold hat col
  simp_rw [←FloorBlocks.mul]
  exact comm _ _ (fun i j => sign s b j * grid f h s i j)

theorem low (f : ℕ → ℝ) (h s : ℕ) :
    ∑ b ∈ nz s, (pair f h s 0 b)^2 = L f h s := by
  simp only [col_zero,L,mean_col,variance]

theorem high (f : ℕ → ℝ) (h s : ℕ) :
    ∑ a ∈ nz (h-s), (pair f h s a 0)^2 = U f h s := by
  simp only [row_zero,U,mean,variance]

theorem full (f : ℕ → ℝ) (h s : ℕ) :
    ∑ a ∈ range (2^(h-s)), ∑ b ∈ range (2^s), (pair f h s a b)^2 =
      μ (h-s) (fun i => μ s (fun j => (grid f h s i j)^2)) := by
  rw [sum_comm]
  unfold pair
  simp_rw [parseval (h-s),←parseval s (grid f h s _)]
  unfold μ
  rw [←sum_div,sum_comm]

theorem mixed (f : ℕ → ℝ) (h s : ℕ) :
    ∑ a ∈ nz (h-s), ∑ b ∈ nz s, (pair f h s a b)^2 = W f h s := by
  have p := full f h s
  rw [peel,peel,low,row_zero,zero] at p
  have e : ∑ a ∈ nz (h-s), ∑ b ∈ range (2^s), (pair f h s a b)^2 =
      U f h s + ∑ a ∈ nz (h-s), ∑ b ∈ nz s, (pair f h s a b)^2 := by
    rw [←high,←sum_add_distrib]
    exact sum_congr rfl (fun i _ => peel s _)
  rw [e] at p
  have c := FloorBlocks.split f h s
  unfold V at c
  simp_rw [center s (grid f h s _)] at c
  rw [add,sub,mul,const] at c
  unfold mean row at *
  linarith only [p,c]

def digit (k i t : ℕ) : ℝ :=
  if k.testBit t && i.testBit t then -1 else 1

theorem topBit {k s : ℕ} (h : k<2^(s+1)) :
    k.testBit s = decide (¬ k < 2^s) := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have l := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos s)).mpr
    (show k<2*2^s by rwa [←pow_succ'])
  have q := Nat.div_lt_iff_lt_mul (k:=2^s) (x:=k) (y:=1) (Nat.two_pow_pos s)
  rw [one_mul] at q
  rw [Nat.mod_eq_of_lt l]
  simp only [decide_eq_decide]
  omega

theorem bits {k i s : ℕ} (p : k<2^s) (q : i<2^s) :
    sign s k i = ∏ t ∈ range s, digit k i t := by
  induction s generalizing k i with
  | zero => simp [sign]
  | succ s ih =>
    rw [sign,ih (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.mod_lt _ (Nat.two_pow_pos _)),
      prod_range_succ]
    congr 1
    · apply prod_congr rfl
      intro t ht
      simp [digit,Nat.testBit_mod_two_pow,mem_range.mp ht]
    rw [digit,topBit p,topBit q]
    by_cases a : k<2^s <;> by_cases b : i<2^s <;> simp [a,b]

theorem tensor {a b i j d s : ℕ} (p : a<2^d) (q : b<2^s) (l : i<2^d) (m : j<2^s) :
    sign (s+d) (2^s*a+b) (2^s*i+j) = sign d a i * sign s b j := by
  have h {a b : ℕ} (p : a<2^d) (q : b<2^s) : 2^s*a+b < 2^(s+d) := by
    have u := Nat.mul_le_mul_left (2^s) p
    rw [Nat.mul_succ] at u
    rw [pow_add];omega
  rw [bits (h p q) (h l m),bits p l,bits q m,prod_range_add,mul_comm]
  congr 1
  · apply prod_congr rfl
    intro t _
    simp [digit,Nat.testBit_two_pow_mul_add _ q,Nat.testBit_two_pow_mul_add _ m]
  apply prod_congr rfl
  intro t ht
  simp [digit,Nat.testBit_two_pow_mul_add _ q,Nat.testBit_two_pow_mul_add _ m,mem_range.mp ht]

theorem flatten (f : ℕ → ℝ) {h s a b : ℕ}
    (r : s≤h) (p : a<2^(h-s)) (q : b<2^s) :
    pair f h s a b = hat h (fun i => f (2^h+i)) (2^s*a+b) := by
  let g := fun x => sign h (2^s*a+b) (x-2^h) * f x
  trans mean g h s
  · unfold pair hat mean row
    apply FloorBlocks.congr
    intro i hi
    rw [←FloorBlocks.mul]
    apply FloorBlocks.congr
    intro j hj
    have e := tensor p q hi hj
    rw [Nat.add_sub_of_le r] at e
    unfold grid g
    rw [show 2^h+i*2^s+j-2^h=2^s*i+j by rw [Nat.mul_comm i];omega,e,mul_assoc]
  rw [shell _ r,Q3ShellCount.box,sum_Ico_eq_sum_range,
    show 2^(h+1)-2^h=2^h by rw [pow_succ];omega,hat,μ]
  congr 1
  exact sum_congr rfl fun i _ => by simp [g]

#print axioms bits
#print axioms tensor
#print axioms flatten
#print axioms parseval
#print axioms low
#print axioms high
#print axioms mixed
end
end FloorWalsh
