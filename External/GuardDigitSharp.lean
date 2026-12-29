-- Lean 4.30.0-rc2. Approximate ratios, arbitrary individual landing gates.
import GuardDigitGate
import StripGatePixel
namespace GuardDigitSharp
open GuardDigitRatio GuardDigitPhase GuardDigitIndex StripGatePixel StripGateClock FloorVisits
open OddCharge Clock24 CrossScale Finset Classical
noncomputable section
def near (N a b : ℝ) := N*a≤(N+1)*b ∧ N*b≤(N+1)*a
theorem compose {N a b c : ℝ} (p : 1≤N) (u : near (4*N) a b) (v : near (4*N) b c) :
    near N a c := by
  have t {a b c : ℝ} (u : near (4*N) a b) (v : near (4*N) b c) : N*a≤(N+1)*c := by
    have h : 0≤c := by
      have g : 0≤b+c := by linarith [v.1,v.2]
      by_contra! r
      linarith only [g,v.1,r,mul_le_mul_of_nonneg_left (by linarith : c≤b) (by linarith : 0≤4*N)]
    apply le_of_mul_le_mul_left _ (by linarith : 0<16*N)
    linarith only [mul_le_mul_of_nonneg_left u.1 (by linarith : 0≤4*N),
      mul_le_mul_of_nonneg_left v.1 (by linarith : 0≤4*N+1),h,mul_le_mul_of_nonneg_right p h]
  exact ⟨t u v,t ⟨v.2,v.1⟩ ⟨u.2,u.1⟩⟩
theorem mul {N a b f : ℝ} (u : near N a b) (p : 0≤f) : near N (f*a) (f*b) := by
  constructor <;> linarith only [mul_le_mul_of_nonneg_left u.1 p,mul_le_mul_of_nonneg_left u.2 p]
def prec (w : ℕ) := 4*(4*scale w)
theorem exact {N a : ℝ} (p : 0≤a) : near N a a := by unfold near; constructor <;> linarith
theorem approx {x h b w z i : ℕ} (v : valid h b (w+8)) (g : x∈Good h)
    (p : Landing (2^b) x z i) : near (prec w) x (GuardDigitRatio.norm x i) := by
  have t := (entry g v p).2.2.2.2.2.2
  have l := ordered x i
  have a : 2^(w+8)*top x i ≤ (2^(w+8)+1)*base x i := by
    have e : top x i=base x i+loss x i := (Nat.add_sub_of_le l).symm
    have u : loss x i ≤ 2^(w+8)*loss x i := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
    rw [pow_succ,mul_right_comm] at t
    rw [e,mul_add,add_mul,one_mul];omega
  have e : prec w=(2:ℝ)^(w+8) := by
    unfold prec scale
    rw [show w+8=w+4+4 by omega,pow_add (2:ℝ) (w+4)];ring
  rw [e]
  unfold GuardDigitRatio.norm
  constructor
  · have h : (x:ℝ) ≤ (top x i:ℝ)/3^odds x i := by
      rw [le_div_iff₀ (by positivity),mul_comm];unfold base at l;exact_mod_cast l
    exact mul_le_mul (by linarith) h (by positivity) (by positivity)
  rw [← mul_div_assoc,div_le_iff₀ (by positivity),mul_assoc,mul_comm (x:ℝ)]
  unfold base at a
  exact_mod_cast a

def label (w x c : ℕ) (r : ℝ) := near (scale w) (x+c) (r*x)
theorem cone {w x c : ℕ} {r : ℝ} (u : x<c) (p : label w x c r) :
    (1:ℝ)/2 ≤ r-1 ∧
    scale w*c-3*c ≤ scale w*(r-1)*x ∧ scale w*(r-1)*x ≤ scale w*c+3*c := by
  have f : (x:ℝ)<c := by exact_mod_cast u
  have k : 16≤scale w := by
    unfold scale
    exact (by norm_num : (16:ℝ)≤2^4).trans (pow_le_pow_right₀ (by norm_num) (by omega))
  obtain ⟨a,g⟩ := p
  have d : scale w*(r-1)*x ≤ scale w*c+3*c := by linarith [Nat.cast_nonneg (α:=ℝ) c]
  have o : r*x≤3*c := by
    by_contra! v
    linarith only [d,mul_nonneg (sub_nonneg.mpr k) (sub_nonneg.mpr v.le),
      mul_nonneg (sub_nonneg.mpr k) (sub_nonneg.mpr f.le),mul_le_mul_of_nonneg_right k (Nat.cast_nonneg (α:=ℝ) c),v,f,Nat.cast_nonneg (α:=ℝ) c]
  have z : scale w*c-3*c ≤ scale w*(r-1)*x := by linarith only [a,o]
  refine ⟨?_,z,d⟩
  by_contra! v
  have t1 : 0≤scale w := by linarith
  linarith only [z,mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right v.le
    (Nat.cast_nonneg (α:=ℝ) x)) t1,mul_le_mul_of_nonneg_left f.le t1,
    mul_le_mul_of_nonneg_right k (Nat.cast_nonneg (α:=ℝ) c),f,Nat.cast_nonneg (α:=ℝ) x]
theorem close {w x y c h : ℕ} {r : ℝ} 
    (u : x<c) (v : y<c) (s : x<2^(h+1)) (a : w≤h+1)
    (p : label w x c r) (q : label w y c r) : y-x<2^(h+1-w) := by
  obtain ⟨z,b,_⟩ := cone u p
  have d := (cone v q).2.2
  have k : 16≤scale w := by
    unfold scale
    exact (by norm_num : (16:ℝ)≤2^4).trans (pow_le_pow_right₀ (by norm_num) (by omega))
  have f : (c:ℝ) ≤ 2*(r-1)*x := by
    by_contra! t
    linarith only [b,mul_le_mul_of_nonneg_left t.le (by linarith : 0≤scale w),
      mul_le_mul_of_nonneg_right k (Nat.cast_nonneg (α:=ℝ) c), t,
      mul_nonneg (by linarith : 0≤r-1) (Nat.cast_nonneg (α:=ℝ) x)]
  have e : (x:ℝ)<2^(h+1) := by exact_mod_cast s
  by_contra! n
  have m : (x:ℝ)+2^(h+1-w) ≤ y := by
    exact_mod_cast (show x+2^(h+1-w)≤y by have := Nat.two_pow_pos (h+1-w);omega)
  have g := mul_le_mul_of_nonneg_left m (show 0≤scale w*(r-1) from
    mul_nonneg (by linarith) (by linarith))
  have t : scale w*2^(h+1-w)=16*(2:ℝ)^(h+1) := by
    unfold scale
    rw [← pow_add,show w+4+(h+1-w)=4+(h+1) by omega,pow_add];norm_num
  have j := mul_lt_mul_of_pos_left e (by linarith : 0<r-1)
  linarith only [b,d,f,g,congrArg (fun z => z*(r-1)) t,j,
    mul_nonneg (by linarith : 0≤r-1) (Nat.cast_nonneg (α:=ℝ) x)]
def hit (w d j y : ℕ) (a : ℝ) := ∃ r, near (scale w) y (r*value d j y) ∧ Dyadic r a
theorem decode {d j y b f w z i v t : ℕ} {a : ℝ} {k : ℕ × ℕ}
    (u : valid (j-d) b (w+8)) (q : valid j f (w+8))
    (g : value d j y ∈ Good (j-d)) (l : y∈Good j)
    (m : Landing (2^b) (value d j y) z i) (n : Landing (2^f) y v t)
    (pa : 0≤a) (e : near (prec w) v (a*z))
    (h : odds (value d j y) i+k.2=odds y t+k.1) : hit w d j y (a*3^k.1/3^k.2) := by
  let x := value d j y
  let r := (2:ℝ)^t*(a*3^k.1/3^k.2)/2^i
  refine ⟨r,?_,i,t,by unfold r;field_simp⟩
  have o : (3:ℝ)^odds x i*3^k.2=3^odds y t*3^k.1 := by
    change odds x i+k.2=_ at h
    rw [← pow_add,← pow_add,h]
  have E : (2:ℝ)^t/3^odds y t*(a*z)=r*GuardDigitRatio.norm x i := by
    change run x i=z ∧ _ at m
    unfold r GuardDigitRatio.norm OddCharge.top
    rw [m.1]
    push_cast
    field_simp
    linear_combination a*(z:ℝ)*o
  have F : (2:ℝ)^t/3^odds y t*v=GuardDigitRatio.norm y t := by
    unfold GuardDigitRatio.norm OddCharge.top
    rw [n.1];push_cast;ring
  have A := mul e (show 0≤(2:ℝ)^t/3^odds y t by positivity)
  rw [E,F] at A
  have B := approx u g m
  have s : 1≤scale w := one_le_pow₀ (by norm_num)
  have R : 0≤r := by unfold r;positivity
  exact compose s (compose (by linarith : 1≤4*scale w) (approx q l n) A)
    (compose (by linarith : 1≤4*scale w) (mul ⟨B.2,B.1⟩ R) (GuardDigitSharp.exact (by positivity)))
#print axioms decode
#print axioms close
end
end GuardDigitSharp
