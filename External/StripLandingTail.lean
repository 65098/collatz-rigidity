-- Lean 4.30.0-rc2. Uniform harmonic tail before a first landing, using SharedTrace.
import StripBillRange
import SharedTrace
namespace StripLandingTail
open SharedTrace CrossScale Clock24 OddCharge FloorVisits Finset Classical
noncomputable section
def decay (k : ℕ) := (19/20:ℝ)^k
def level (k : ℕ) := 2^(9*k)
def trace (x : ℕ) := Trace 1 (fun _ => x)

theorem layer {k x : ℕ} {A : Finset ℕ}
    (p : ∀ v∈A, level k ≤ v ∧ v<level (k+1) ∧ trace x v) :
    ∑ v∈A, (v:ℝ)⁻¹ ≤ 12000*decay k := by
  have q : A ⊆ (range (level (k+1))).filter (trace x) :=
    fun v a => mem_filter.mpr ⟨mem_range.mpr (p v a).2.1,(p v a).2.2⟩
  have h := traceBudget (9*(k+1)) k 1 (fun _ => x) (by omega)
  have c : 20^k*A.card ≤ 22*(19^k*level (k+1))+20^k*(9*k) := by
    rw [mul_one] at h
    have l : A.card ≤ PrimitiveRoots.tally (trace x) (level (k+1)) := by
      have t := StripLaw.count (trace x) (level (k+1))
      exact_mod_cast (show (A.card:ℝ)≤PrimitiveRoots.tally (trace x) (level (k+1)) by
        rw [t];exact_mod_cast card_le_card q)
    exact (Nat.mul_le_mul_left _ l).trans h
  have e : 20^k*(9*k) ≤ 9*(19^k*level k) := by
    rw [mul_left_comm,level,pow_mul,← mul_pow]
    apply Nat.mul_le_mul_left
    apply (Nat.mul_le_mul_left _ (Nat.lt_two_pow_self (n:=k)).le).trans
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (by decide) k
  rw [show level (k+1)=level k*512 by unfold level;rw [mul_add,pow_add];rfl] at c
  have z : 20^k*A.card ≤ 12000*(19^k*level k) := by
    rw [← mul_assoc (19^k)] at c
    omega
  apply (sum_le_card_nsmul _ _ ((level k:ℝ)⁻¹) (fun v a => ?_)).trans
  · rw [nsmul_eq_mul,← div_eq_mul_inv,decay,div_pow,← mul_div_assoc,
      div_le_div_iff₀ (by unfold level;positivity) (by positivity),mul_comm _ ((20:ℝ)^k),mul_assoc (12000:ℝ)]
    exact_mod_cast z
  rw [← one_div,← one_div]
  exact one_div_le_one_div_of_le (by unfold level;positivity) (by exact_mod_cast (p v a).1)

theorem tail {k x : ℕ} {A : Finset ℕ}
    (p : ∀ v∈A, level k ≤ v ∧ trace x v) :
    ∑ v∈A, (v:ℝ)⁻¹ ≤ 240000*decay k := by
  suffices t : ∀ d : ℕ, ∀ k : ℕ, ∀ A : Finset ℕ,
      (∀ v∈A, level k ≤ v ∧ v<level (k+d) ∧ trace x v) →
      ∑ v∈A, (v:ℝ)⁻¹ ≤ 240000*decay k by
    apply t (A.sup id) k A
    intro v a
    refine ⟨(p v a).1,?_,(p v a).2⟩
    have b : v≤A.sup id := le_sup (f:=id) a
    exact lt_of_le_of_lt (by omega : v≤9*(k+A.sup id)) Nat.lt_two_pow_self
  intro d
  induction d with
  | zero =>
    intro i U u
    have b : U=∅ := eq_empty_iff_forall_notMem.mpr fun v a => (u v a).2.1.not_ge (u v a).1
    rw [b,sum_empty];unfold decay;positivity
  | succ d ih =>
    intro i U u
    rw [← sum_filter_add_sum_filter_not U (fun v => v<level (i+1))]
    have g : (∑ v∈U.filter (fun v => v<level (i+1)), (v:ℝ)⁻¹) ≤ 12000*decay i := by
      apply layer (x:=x)
      intro v a
      obtain ⟨m,b⟩ := mem_filter.mp a
      exact ⟨(u v m).1,b,(u v m).2.2⟩
    apply (add_le_add g (ih (i+1) _ (fun v a => ?_))).trans
    · unfold decay;rw [pow_succ];exact le_of_eq (by ring)
    obtain ⟨m,b⟩ := mem_filter.mp a
    rw [show i+1+d=i+(d+1) by omega]
    exact ⟨le_of_not_gt b,(u v m).2⟩
theorem harmonic (x n : ℕ) :
    (loss x n:ℝ) ≤ (∑ i∈range n, (run x i:ℝ)⁻¹) * top x n := by
  induction n with
  | zero => simp [loss,top,base,run,odds]
  | succ n ih =>
    rw [exactLoss,sum_range_succ]
    rcases update x n with ⟨h,e,_⟩|⟨h,e,_⟩
    · rw [if_pos h,e,add_mul]
      exact ih.trans (le_add_of_nonneg_right (by positivity))
    rw [if_neg (by omega),e];push_cast
    have a : 0<(run x n:ℝ) := by exact_mod_cast (by omega : 0<run x n)
    have u : ((run x n:ℝ)⁻¹)*top x n=(2:ℝ)^n := by
      unfold top;push_cast;field_simp
    rw [add_mul]
    apply add_le_add
    · have c := mul_le_mul_of_nonneg_left ih (by norm_num : (0:ℝ)≤3)
      rw [mul_left_comm (3:ℝ)] at c
      exact c.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity))
        (by positivity))
    rw [mul_add,mul_left_comm,u]
    linarith [show 0≤(2:ℝ)^n by positivity,show 0≤(run x n:ℝ)⁻¹*2^n by positivity]

theorem unique {L x z n : ℕ} (p : Landing L x z n) :
    Set.InjOn (run x) (range n : Set ℕ) := by
  have a {i j : ℕ} (l : i<j) (v : j<n) (q : run x i=run x j) : False := by
    have b := p.2.2 (i+(n-j)) (by omega)
    rw [shifted,q,← shifted,Nat.add_sub_of_le v.le,p.1] at b
    exact b.not_ge p.2.1
  intro i b j c q
  rcases lt_trichotomy i j with l|l|l
  · exact (a l (mem_range.mp c) q).elim
  · exact l
  exact (a l (mem_range.mp b) q.symm).elim

theorem ratio {L x z n k : ℕ} (p : Landing L x z n) (u : level k≤L) :
    (loss x n:ℝ) ≤ 240000*decay k*top x n := by
  apply (harmonic x n).trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have g : ∀ v∈(range n).image (run x), level k≤v ∧ trace x v := by
    intro v a
    obtain ⟨i,b,rfl⟩ := mem_image.mp a
    exact ⟨u.trans (p.2.2 i (mem_range.mp b)).le,0,by decide,i,rfl⟩
  have r := tail g
  rwa [sum_image (unique p)] at r

theorem cheap {L x z n k R : ℕ} (p : Landing L x z n) (u : level k≤L)
    (s : R*(240000*decay k)≤1) : R*loss x n ≤ top x n := by
  have a := mul_le_mul_of_nonneg_left (ratio p u) (Nat.cast_nonneg (α:=ℝ) R)
  rw [← mul_assoc] at a
  have b := a.trans (mul_le_mul_of_nonneg_right s (Nat.cast_nonneg (α:=ℝ) (top x n)))
  rw [one_mul] at b
  exact_mod_cast b
#print axioms layer
#print axioms tail
#print axioms ratio
#print axioms cheap
end
end StripLandingTail
