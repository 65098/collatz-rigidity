-- Lean 4.30.0-rc2, joint cache TurnSeries. Finite localization of the rotation argument.
import TurnSeries

namespace StripMesh
open GateTest OrbitPower TurnBudget OrbitLeak Filter PrimitiveRoots
noncomputable section

def Good (k : ℕ) : Prop :=
  ∃ q : ℕ, 16*2^k < q ∧ q ≤ 64*2^k ∧ TurnMesh.Dense q

theorem often : ∃ᶠ k in atTop, Good k := by
  rw [frequently_atTop]
  intro H
  obtain ⟨q,hq,a⟩ := LogApprox.dense (2^(H+5))
  have hp := Nat.two_pow_pos (H+5)
  let k := q.log2 - 5
  have h : H+5 ≤ q.log2 := (Nat.le_log2 (by omega)).mpr hq.le
  have e : q.log2 = k+5 := by unfold k; omega
  have u := Nat.log2_self_le (show q≠0 by omega)
  have v : q < 2^(q.log2+1) := Nat.lt_log2_self
  rw [e,pow_add] at u
  rw [e,show k+5+1=k+6 by omega,pow_add] at v
  have := Nat.two_pow_pos k
  exact ⟨k,by omega,q,by omega,by omega,a⟩

def fee (h : ℕ) : ℝ := ((shell (2^h) : ℝ)+1)/2^h
def cost (k d : ℕ) : ℝ := ∑ i ∈ Finset.range d, fee (k+1+i)

theorem le_cost (k : ℕ) {d D : ℕ} (b : d≤D) : cost k d ≤ cost k D :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono b)
    (fun _ _ _ => by unfold fee;positivity)

theorem priced (k d : ℕ) :
    (debt (2^k) d : ℝ) / (2^d * 2^k) ≤ 2*cost k d := by
  induction d with
  | zero => simp [debt,cost]
  | succ d ih =>
    have a : (born (2^(d+1)*2^k) : ℝ) ≤ 2*(shell (2^(d+1)*2^k) : ℝ)+1 := by
      exact_mod_cast born_le _
    have b : (born (2^(d+1)*2^k) : ℝ)/(2^(d+1)*2^k) ≤ 2*fee (k+1+d) := by
      unfold fee
      rw [show k+1+d=d+1+k by omega,pow_add (2:ℕ) (d+1) k,pow_add (2:ℝ) (d+1) k,
          ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    unfold cost at *
    rw [debt,Finset.sum_range_succ, mul_add, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
      add_div]
    refine add_le_add (le_trans (le_of_eq ?_) ih) b
    rw [pow_succ'];field_simp

def Both (c k : ℕ) : Prop := ∀ N≥2^k,
  N ≤ c*tally (fun x => Converges (N+x)) N ∧
  N ≤ c*tally (fun x => ¬Converges (N+x)) N

theorem localStep {c k : ℕ} (a : Good k) (y : Both c k) (m : ℕ) :
    1 ≤ (768*(c:ℝ)*c)*cost k (m+2) + (27648*c*2^k)*fee (k+4+m) := by
  obtain ⟨q,l,u,b⟩ := a
  let d := m+2
  let N := 2^d*2^k
  have kp := Nat.two_pow_pos k
  have mp := Nat.two_pow_pos m
  have dp : 2^d = 4*2^m := by unfold d; rw [pow_add,mul_comm]; rfl
  have kn : 2^k ≤ N := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos d)
  have big : 2 ≤ N := by
    have : 2^d ≤ N := Nat.le_mul_of_pos_right _ kp
    omega
  have room : 4*N < q*2^m := by
    unfold N
    rw [dp,show 4*(4*2^m*2^k)=16*2^k*2^m by ring]
    exact Nat.mul_lt_mul_of_pos_right l mp
  have bound := OrbitMix.bound (TurnMesh.net (by omega) room b) (K:=2^k) (L:=2^d)
    rfl (by omega) big u (y N kn).1 (y _ le_rfl).2
  have proj : B N ≤ 3*shell (4*N) := by
    unfold B shell
    rw [show 2*(4*N)=8*N by omega]
    exact OrbitProject.project N
  have w : N ≤ c*(384*c*debt (2^k) d+6*(64*2^k)*(18*(shell (4*N)+1))) :=
    bound.trans (Nat.mul_le_mul_left _ (Nat.add_le_add
      (Nat.mul_le_mul_left _ (carry _ _))
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ u) (by omega))))
  have v : (N:ℝ) ≤ c*(384*(c:ℝ)*debt (2^k) d+6*(64*2^k)*(18*((shell (4*N):ℝ)+1))) :=
    by exact_mod_cast w
  have r : (debt (2^k) d:ℝ)/(N:ℝ) ≤ 2*cost k d := by
    unfold N;push_cast;exact priced _ _
  have z : fee (k+4+m)=((shell (4*N):ℝ)+1)/(4*N) := by
    unfold fee N
    rw [show k+4+m=2+d+k by unfold d;omega,pow_add (2:ℕ) (2+d) k,pow_add (2:ℕ) 2 d,
      pow_add (2:ℝ) (2+d) k,pow_add (2:ℝ) 2 d]
    push_cast; norm_num [mul_assoc]
  rw [z]
  have p : (0:ℝ)<N := by exact_mod_cast (by omega : 0<N)
  have j := mul_le_mul_of_nonneg_left ((div_le_iff₀ p).mp r)
    (by positivity : (0:ℝ)≤384*c*c)
  change _ ≤ 768*(c:ℝ)*c*cost k d + _
  field_simp
  linarith only [j,v]

def scale (c : ℕ) : ℝ := 768*c*(c:ℝ)+27648*c+1

theorem integrate {c k : ℕ} (a : Good k) (y : Both c k) (M : ℕ) :
    (M:ℝ) ≤ (768*c*(c:ℝ)*M+27648*c*2^k)*cost k (M+3) := by
  have s (i : ℕ) (l : i<M) :
      1 ≤ (768*(c:ℝ)*c)*cost k (M+3) + (27648*c*2^k)*fee (k+4+i) :=
    (localStep a y i).trans (add_le_add
      (mul_le_mul_of_nonneg_left (le_cost k (by omega)) (by positivity)) le_rfl)
  have w := Finset.sum_le_sum (s:=Finset.range M) (fun i l => s i (Finset.mem_range.mp l))
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one,Finset.sum_add_distrib,
    Finset.sum_const,Finset.card_range,nsmul_eq_mul,← Finset.mul_sum] at w
  have b : ∑ i ∈ Finset.range M, fee (k+4+i) ≤ cost k (M+3) := by
    unfold cost
    rw [Nat.add_comm M,Finset.sum_range_add]
    simp only [← add_assoc, show k+1+3=k+4 by omega]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun i _ => by unfold fee;positivity)
  rw [add_mul]
  apply w.trans
  exact add_le_add (by exact le_of_eq (by ring)) (mul_le_mul_of_nonneg_left b (by positivity))

theorem unit {c k : ℕ} (a : Good k) (y : Both c k) :
    1 ≤ scale c * cost k (2^k+3) := by
  have r := integrate a y (2^k)
  rw [Nat.cast_pow,Nat.cast_ofNat] at r
  have nn : 0≤cost k (2^k+3) := Finset.sum_nonneg fun _ _ => by unfold fee;positivity
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ)<2^k)
  unfold scale
  linarith only [r,mul_nonneg (by positivity : (0:ℝ)≤2^k) nn]

def band (k D : ℕ) := ∑ i ∈ Finset.range D, LeakSeries.term (k+1+i)
def width (k : ℕ) := 2^k+3

theorem clean (k D : ℕ) : cost k D ≤ band k D + (1/2:ℝ)^k := by
  suffices cost k D + (1/2:ℝ)^(k+D) = band k D + (1/2:ℝ)^k from
    (le_add_of_nonneg_right (by positivity)).trans this.le
  induction D with
  | zero => simp [cost,band]
  | succ D ih =>
    unfold cost band at *
    rw [Finset.sum_range_succ,Finset.sum_range_succ,fee,LeakSeries.term,
      show k+1+D=k+D+1 by omega,pow_succ (2:ℝ) (k+D),← Nat.add_assoc,pow_succ (1/2:ℝ) (k+D)]
    have e : (1/2:ℝ)^(k+D) = 1/(2:ℝ)^(k+D) := by rw [div_pow,one_pow]
    have f (x : ℝ) : (x+1)/(2^(k+D)*2) = x/(2^(k+D)*2)+ (1/(2:ℝ)^(k+D))/2 :=
      by field_simp
    rw [f];linarith

theorem forced (bad : ∃ x, 0<x ∧ ¬Converges x) :
    ∃ ε : ℝ, 0<ε ∧ ∀ᶠ k in atTop, Good k → ε ≤ band k (width k) := by
  obtain ⟨c,L,v⟩ := BoundaryDensity.both bad
  have p : 0<scale c := by unfold scale;positivity
  let ε := 1/(2*scale c)
  have e : 0<ε := by unfold ε;positivity
  refine ⟨ε,e,?_⟩
  have g := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num)
  filter_upwards [eventually_ge_atTop L,g.eventually (gt_mem_nhds e)] with k l h
  intro a
  have f := unit (c:=c) a (fun N b => v N (by have := Nat.lt_two_pow_self (n:=k);omega))
  have r : 2*ε ≤ cost k (width k) := by
    unfold ε width
    field_simp
    linarith
  linarith [clean k (width k)]

#print axioms often
#print axioms localStep
#print axioms integrate
#print axioms forced
end
end StripMesh
