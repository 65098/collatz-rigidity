-- Lean 4.30-rc2. A stopped exponential sum on actual integer lifts.
import GuardClockSlope
import GuardArmWalk
namespace GuardClockTail
open CrossScale Clock24 Real PrimitiveRoots WordCover Classical
noncomputable section

def dev (x i : ℕ) : ℝ := 2*(odds x i:ℝ)-i
def val (a : ℝ) (x i : ℕ) := exp (a*dev x i-i*a^2/2)
def bank (x i : ℕ) := val (1/128) x i + val (-(1/128)) x i

theorem pair (a : ℝ) (x i : ℕ) :
    val a x (i+1)+val a (x+2^i) (i+1)≤2*val a x i := by
  have e := DeepFork.shadow x 1 i
  simp only [mul_one] at e
  have o : 3^(odds x i)%2=1 := by rw [Nat.pow_mod];simp
  have f : dev (x+2^i) (i+1)+dev x (i+1)=2*dev x i := by
    have u : (run x i+3^odds x i)%2+run x i%2=1 := by omega
    have g : (((run x i+3^odds x i)%2:ℕ):ℝ)+(run x i%2:ℕ)=1 := by exact_mod_cast u
    unfold dev
    rw [odds,e.1,e.2,odds.eq_2 x i]
    push_cast
    linarith
  have z : dev x (i+1)=dev x i+1 ∨ dev x (i+1)=dev x i-1 := by
    unfold dev
    rw [odds]
    rcases (by omega : run x i%2=0 ∨ run x i%2=1) with l|l
    · right;rw [l];push_cast;ring
    left;rw [l];push_cast;ring
  let u := a*dev x i-i*a^2/2
  have g := Real.cosh_le_exp_half_sq a
  rw [Real.cosh_eq] at g
  have w : exp (u-a^2/2)*(exp a+exp (-a))≤2*exp u := by
    have v := mul_le_mul_of_nonneg_left g (Real.exp_pos (u-a^2/2)).le
    rw [← exp_add,sub_add_cancel] at v
    linarith
  unfold val
  rw [Nat.cast_add,Nat.cast_one]
  rcases z with l|l
  · rw [show a*dev x (i+1)-(i+1:ℝ)*a^2/2=u-a^2/2+a by unfold u;rw [l];ring,
        show a*dev (x+2^i) (i+1)-(i+1:ℝ)*a^2/2=u-a^2/2+(-a) by
          unfold u;rw [eq_sub_of_add_eq f,l];ring,exp_add,exp_add _ (-a),← mul_add]
    exact w
  rw [show a*dev x (i+1)-(i+1:ℝ)*a^2/2=u-a^2/2+(-a) by unfold u;rw [l];ring,
      show a*dev (x+2^i) (i+1)-(i+1:ℝ)*a^2/2=u-a^2/2+a by
        unfold u;rw [eq_sub_of_add_eq f,l];ring,exp_add,exp_add _ a,add_comm,← mul_add]
  exact w

def breach (h x n : ℕ) := ∃ i≤n, i+h/128<2*odds x i ∨ 2*odds x i+h/128 < i
def stake (h x n : ℕ) := if breach h x n then exp (h/32768:ℝ) else bank x n

theorem payoff (h x n : ℕ) (g : breach h x (n+1)) (f : ¬breach h x n)
    (v : n+1≤h) : exp (h/32768:ℝ)≤bank x (n+1) := by
  obtain ⟨i,b,u⟩ := g
  have w : i=n+1 := by
    by_contra a
    exact f ⟨i,by omega,u⟩
  subst i
  have a : ((n+1:ℕ):ℝ)≤h := by exact_mod_cast v
  unfold bank val dev
  rcases u with q|q
  · have y : h+128*(n+1)≤256*odds x (n+1) := by omega
    have z : (h:ℝ)+128*↑(n+1:ℕ)≤256*(odds x (n+1):ℝ) := by exact_mod_cast y
    apply le_add_of_le_of_nonneg _ (exp_pos _).le
    rw [exp_le_exp];linarith
  have y : h+256*odds x (n+1)≤128*(n+1) := by omega
  have z : (h:ℝ)+256*(odds x (n+1):ℝ)≤128*↑(n+1:ℕ) := by exact_mod_cast y
  apply le_add_of_nonneg_of_le (exp_pos _).le
  rw [exp_le_exp];linarith

theorem shift (x h n : ℕ) : breach h (x+2^n) n ↔ breach h x n := by
  have u (i : ℕ) (v : i≤n) : odds (x+2^n) i=odds x i := by
    have f := (DeepFork.shadow x (2^(n-i)) i).1
    rw [← pow_add,Nat.add_sub_of_le v] at f
    exact f
  constructor <;> rintro ⟨i,l,e⟩ <;> exact ⟨i,l,by simpa only [u i l] using e⟩

theorem step (h x n : ℕ) (v : n+1≤h) :
    stake h x (n+1)+stake h (x+2^n) (n+1)≤2*stake h x n := by
  have f (y : ℕ) (a : breach h y n) : breach h y (n+1) := by
    obtain ⟨i,l,e⟩ := a
    exact ⟨i,by omega,e⟩
  by_cases a : breach h x n
  · simp only [stake,if_pos a,if_pos (f _ a),if_pos (f _ ((shift _ _ _).mpr a)),two_mul]
    exact le_rfl
  have u (y : ℕ) (b : ¬breach h y n) : stake h y (n+1)≤bank y (n+1) := by
    unfold stake
    split
    · exact payoff _ _ _ (by assumption) b v
    exact le_rfl
  rw [show stake h x n=bank x n by simp [stake,a]]
  apply le_trans (add_le_add (u x a) (u _ (mt (shift x h n).mp a)))
  unfold bank
  linarith [pair (1/128) x n,pair (-(1/128)) x n]

theorem sum (h n m : ℕ) (v : n≤h) :
    (∑ i ∈ Finset.range (2^n), stake h (m+i) n)≤2*2^n := by
  induction n with
  | zero =>
    have a : ¬breach h m 0 := by
      rintro ⟨i,l,e⟩
      rw [show i=0 by omega,odds] at e;omega
    simp [stake,a,bank,val,dev,odds];norm_num
  | succ n ih =>
    rw [pow_succ,mul_two,Finset.sum_range_add,← Finset.sum_add_distrib]
    apply le_trans (Finset.sum_le_sum (fun i _ => show
      stake h (m+i) (n+1)+stake h (m+(2^n+i)) (n+1) ≤ 2*stake h (m+i) n by
        rw [add_comm (2^n),← add_assoc];exact step _ _ _ v))
    rw [← Finset.mul_sum,pow_succ']
    exact mul_le_mul_of_nonneg_left (ih (by omega)) (by norm_num)

theorem count (h m : ℕ) :
    (tally (fun i => breach h (m+i) h) (2^h):ℝ)*exp (h/32768:ℝ) ≤ 2*2^h := by
  rw [GuardArmWalk.asSum,Finset.sum_mul]
  apply le_trans _ (sum h h m le_rfl)
  apply Finset.sum_le_sum
  intro i _
  by_cases b : breach h (m+i) h
  · simp [stake,b,bit]
  simp [stake,b,bit]
  unfold bank val;positivity

#print axioms count
end
end GuardClockTail
