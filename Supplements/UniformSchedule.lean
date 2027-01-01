import UniformQuarter
import ActiveQuarter
namespace UniformQuarter
open ActiveWalk Finset
noncomputable section
def time (A : ℕ → ℕ) (j : ℕ) := ((2^j)^2*A j)^2

theorem doubling (k : ℕ) (s : S) : cap k s ≤ (1/2:ℝ)*cap (2*k) s := by
  unfold cap UniformBarrier.loss
  have a : ((2*k:ℕ):ℝ)=2*k := by push_cast; rfl
  rw [a]
  by_cases b : s.1≤k
  · rw [if_pos b,if_pos (by omega : s.1≤2*k)]
    nlinarith [sq_nonneg (s.1:ℝ)]
  rw [if_neg b]
  split
  · rename_i h
    have v : (k:ℝ)≤s.1 := by exact_mod_cast (by omega : k≤s.1)
    have r : (s.1:ℝ)≤2*k := by exact_mod_cast h
    nlinarith
  nlinarith

def energy (A : ℕ → ℕ) (j : ℕ) := tree (cap (2^j)) (time A j) peak
def paid (W : ℕ → ℕ) (n : ℕ) := ∑ i ∈ range n, rate (W i) i

theorem growth (A : ℕ → ℕ) (a : Monotone A) : Monotone (time A) := by
  intro i j l
  unfold time
  gcongr
  all_goals first | exact a l | norm_num

theorem segment (A W : ℕ → ℕ) (a : Monotone (time A)) (w : Monotone W)
    (m : ∀ i, 2^i≤W (time A i)) (j : ℕ) :
    energy A j + paid W (time A j) ≤
    (1/2:ℝ)*energy A (j+1) + paid W (time A (j+1)) := by
  let t := time A j
  let n := time A (j+1)-t
  have e : time A (j+1)=t+n := (Nat.add_sub_of_le (a (Nat.le_succ j))).symm
  have u := telescope _ _ (step (2^j) (Nat.two_pow_pos j)) t n peak
  unfold energy paid
  rw [e,pow_succ',sum_range_add]
  have v := scale _ (doubling (2^j)) (t+n) peak
  have r : (∑ i ∈ range n, tree (flag (2^j)) (t+i) peak) ≤
      ∑ i ∈ range n, rate (W (t+i)) (t+i) := by
    apply sum_le_sum
    intro i _
    have h := increase ((m j).trans (w (Nat.le_add_right t i))) (t+i)
    rw [event] at h
    exact h
  change tree _ t _ + (∑ i ∈ range t, rate (W i) i) ≤ _
  linarith

theorem finiteEnergy (A W : ℕ → ℕ) (a : Monotone (time A)) (w : Monotone W)
    (m : ∀ i, 2^i≤W (time A i)) (s : Summable (fun i => rate (W i) i)) :
    Summable (energy A) := by
  have pos (i : ℕ) : 0 ≤ rate (W i) i := by unfold rate;positivity
  have nn (j : ℕ) : 0≤energy A j := by
    apply ActiveWalk.nonneg
    intro x
    unfold cap UniformBarrier.loss
    split
    · rename_i e
      have h : (x.1:ℝ)≤↑(2^j:ℕ) := by exact_mod_cast e
      nlinarith [sq_nonneg (x.1:ℝ)]
    positivity
  have b (n : ℕ) : (∑ i ∈ range n, energy A i) + energy A n ≤ 2*paid W (time A n)+2*energy A n := by
    induction n with
    | zero =>
      have u : 0≤paid W (time A 0) := sum_nonneg (fun i _ => pos i)
      rw [sum_range_zero]
      linarith [nn 0]
    | succ n ih =>
      rw [sum_range_succ]
      linarith [segment A W a w m n]
  apply summable_of_sum_range_le (c:=2*∑' i, rate (W i) i) nn
  intro n
  have h := tail W w s _ _ (Nat.two_pow_pos n) (m n)
  have e := s.sum_add_tsum_nat_add (time A n)
  change energy A n ≤ _ at h
  have g := b n
  unfold paid at g
  linarith [nn n]

theorem compulsory (A W : ℕ → ℕ) (a : Monotone (time A)) (p : ∀ j, 1≤A j) (w : Monotone W)
    (m : ∀ i, 2^i≤W (time A i)) (s : Summable (fun i => rate (W i) i)) :
    Summable (fun j => 1/(A j:ℝ)) := by
  obtain ⟨C,c,v⟩ := allBad
  apply Summable.of_nonneg_of_le (fun _ => by positivity) _
    ((finiteEnergy A W a w m s).mul_left (2+3*C))
  intro j
  let k := 2^j
  have b : (1:ℝ)≤A j := by exact_mod_cast p j
  have z : (1:ℝ)≤k := by exact_mod_cast Nat.two_pow_pos j
  have d : 2≤(2+3*C)*(A j:ℝ) := by nlinarith
  have u := UniformBarrier.partialUpper c v (k^2*A j)
  have g := (UniformBarrier.mono (show time A j ≤ (k^2*A j+1)^2 by
    unfold time k;gcongr;omega)).trans u
  push_cast at g
  have r : UniformBarrier.acc (time A j) ≤ ((2+3*C)*A j)*k^2 := by
    have l := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n:=2) z) b
    linarith
  have f : 0<time A j := by unfold time;have := p j;positivity
  obtain ⟨n,e⟩ := Nat.exists_eq_succ_of_ne_zero f.ne'
  unfold energy
  rw [e] at r ⊢
  rw [div_le_iff₀ (by linarith : 0<(A j:ℝ))]
  have h := lower k (Nat.two_pow_pos j) _ d n r
  unfold k at h
  linarith

theorem upperBlock (A W : ℕ → ℕ) (a : Monotone A) (p : ∀ j, 1≤A j)
    (b : ∀ j t, time A j≤t → t<time A (j+1) → W t<2^(j+1)) (D : Budget) (j : ℕ) :
    paid W (time A (j+1)) ≤ paid W (time A j) + 4*Sharp.scale D*(1/(A j:ℝ)) := by
  let k := 2^(j+1)-1
  let n := time A (j+1)-time A j
  have e : time A (j+1)=time A j+n := (Nat.add_sub_of_le (growth A a (Nat.le_succ j))).symm
  unfold paid
  rw [e,sum_range_add]
  apply add_le_add_right
  apply le_trans (b:=∑ i ∈ range n, rate k (time A j+i))
  · apply sum_le_sum
    intro i m
    apply increase
    have h := b j (time A j+i) (by omega) (by have := mem_range.mp m;omega)
    unfold k
    omega
  have r : 1≤(2^j)^2*A j := Nat.mul_pos (by positivity) (p j)
  have u := Sharp.tail D k _ n r
  have l : width k = 2*(2:ℝ)^j := by
    unfold width k
    rw [Nat.cast_sub (Nat.two_pow_pos _)]
    push_cast
    rw [pow_succ];ring
  rw [l] at u
  push_cast at u
  rw [←mul_div_assoc,mul_one,le_div_iff₀ (by exact_mod_cast (p j : 0<A j))]
  apply le_of_mul_le_mul_left _ (by positivity : 0<((2:ℝ)^j)^2)
  unfold time
  linarith

theorem schedule (A W : ℕ → ℕ) (a : Monotone A) (p : ∀ j, 1≤A j) (w : Monotone W)
    (m : ∀ i, 2^i≤W (time A i))
    (b : ∀ j t, time A j≤t → t<time A (j+1) → W t<2^(j+1)) :
    Summable (fun n => rate (W n) n) ↔ Summable (fun j => 1/(A j:ℝ)) := by
  refine ⟨compulsory A W (growth A a) p w m,fun s => ?_⟩
  obtain ⟨D⟩ := existsBudget
  have h (n : ℕ) : paid W (time A n) ≤ paid W (time A 0) +
      4*Sharp.scale D * ∑ j ∈ range n, 1/(A j:ℝ) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ]
      linarith [upperBlock A W a p b D n]
  apply summable_of_sum_range_le (c:=paid W (time A 0)+4*Sharp.scale D*(∑' j, 1/(A j:ℝ)))
    (fun n => by unfold rate;positivity)
  intro n
  have y : n ≤ time A n := by
    have k := Nat.lt_two_pow_self (n:=n)
    have l := Nat.le_mul_of_pos_right ((2^n)^2) (p n)
    exact k.le.trans ((Nat.le_self_pow (by decide : 2≠0) _).trans (l.trans (Nat.le_self_pow (by decide : 2≠0) _)))
  apply le_trans (sum_le_sum_of_subset_of_nonneg (range_mono y) (fun _ _ _ => by unfold rate;positivity))
  apply (h n).trans
  exact add_le_add_right (mul_le_mul_of_nonneg_left (s.sum_le_tsum _ (fun _ _ => by positivity))
    (mul_nonneg (by norm_num) (Sharp.scalePos D))) _
end
end UniformQuarter
#print axioms UniformQuarter.doubling
#print axioms UniformQuarter.growth
#print axioms UniformQuarter.segment
#print axioms UniformQuarter.finiteEnergy
#print axioms UniformQuarter.compulsory
#print axioms UniformQuarter.upperBlock
#print axioms UniformQuarter.schedule
