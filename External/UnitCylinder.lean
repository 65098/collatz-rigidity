import PeriodFloor
import Q2Triangle

/-! Multiplication by powers of 2 reaches every residue of the form 1+3a.
A direct three-lift construction gives a bounded positive exponent. -/
namespace UnitCylinder
open CrossScale SyracuseBalance StreamEdge
noncomputable section

theorem block (m : ℕ) :
    ∃ k : ℕ, 2^(2*3^m) = 1 + 3^(m+1)*(1+3*k) := by
  induction m with
  | zero => exact ⟨0,by decide⟩
  | succ m ih =>
    obtain ⟨k,h⟩ := ih
    refine ⟨k + 3^m*(1+3*k)^2 + (3^m)^2*(1+3*k)^3, ?_⟩
    rw [pow_succ 3 m, ← mul_assoc 2, pow_mul, h, pow_succ 3 (m+1), pow_succ 3 m]
    ring

theorem jump (m x : ℕ) (p : x % 3 = 1) :
    2^(2*3^m)*x ≡ x + 3^(m+1) [MOD 3^(m+1)*3] := by
  obtain ⟨k,h⟩ := block m
  have w : (1+3*k)*x ≡ 1 [MOD 3] := by
    rw [Nat.ModEq, Nat.mul_mod, p]
    simp [Nat.add_mod]
  rw [h,add_mul,one_mul,mul_assoc]
  simpa only [mul_one] using (w.mul_left' (3^(m+1))).add_left x

theorem jumps (m x j : ℕ) (p : x % 3 = 1) :
    2^(2*3^m*j)*x ≡ x + 3^(m+1)*j [MOD 3^(m+1)*3] := by
  induction j with
  | zero => simp [Nat.ModEq]
  | succ j ih =>
    have a : 2^(2*3^m*j)*x % 3 = 1 := by
      have q := ih.of_dvd (dvd_mul_left _ (3^(m+1)))
      change _ % 3 = _ % 3 at q
      rw [q, pow_succ, mul_assoc, Nat.add_mod, p, Nat.mul_mod]
      simp
    rw [Nat.mul_succ (2*3^m) j, Nat.add_comm (2*3^m*j), pow_add 2, mul_assoc (2^(2*3^m)),
        Nat.mul_succ (3^(m+1)) j, ←add_assoc x]
    exact (jump m _ a).trans (ih.add_right _)

theorem digit {x b q : ℕ} (h : x ≡ b [MOD q]) :
    ∃ j : ℕ, j ≤ 2 ∧ x + q*j ≡ b [MOD q*3] := by
  let j := (b/q + 3 - (x/q)%3)%3
  have u : x/q + j ≡ b/q [MOD 3] := by
    have p : 0 ≤ b/q := Nat.zero_le _
    have t : 0 ≤ x/q := Nat.zero_le _
    unfold Nat.ModEq j
    omega
  refine ⟨j,by unfold j; omega,?_⟩
  have d := (u.mul_left' q).add_left (x%q)
  rw [mul_add,← add_assoc,Nat.mod_add_div, show x%q=b%q from h,Nat.mod_add_div] at d
  exact d

theorem cover (m a y : ℕ) (u : y%3 ≠ 0) :
    ∃ e : ℕ, 1 ≤ e ∧ e ≤ 2*3^m ∧ 2^e*y ≡ 1 + 3*a [MOD 3^(m+1)] := by
  induction m with
  | zero =>
    by_cases p : y%3 = 1
    · refine ⟨2,by decide,by decide,?_⟩
      change 4*y%3 = (1+3*a)%3
      omega
    refine ⟨1,by decide,by decide,?_⟩
    change 2*y%3 = (1+3*a)%3
    omega
  | succ m ih =>
    obtain ⟨e,p,t,h⟩ := ih
    obtain ⟨j,l,d⟩ := digit h
    have b := h.of_dvd (dvd_pow_self 3 (Nat.succ_ne_zero m))
    have r : 2^e*y % 3 = 1 := by
      change _ % 3 = _ % 3 at b
      omega
    refine ⟨2*3^m*j+e, by omega, ?_, ?_⟩
    · have g := Nat.mul_le_mul_left (2*3^m) l
      rw [pow_succ]
      omega
    · rw [pow_add 2, mul_assoc (2^(2*3^m*j)), pow_succ 3 (m+1)]
      exact (jumps m _ j r).trans d

theorem lift (m a y : ℕ) (u : y%3 ≠ 0) :
    ∃ x e : ℕ, x%2=1 ∧ x ≡ a [MOD 3^m] ∧ e+1 ≤ 2*3^m ∧ T x = 2^e*y := by
  obtain ⟨e,l,k,h⟩ := cover m a y u
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show e ≠ 0 by omega)
  rw [pow_succ' 2, mul_assoc] at h
  have r := h.of_dvd (dvd_pow_self 3 (Nat.succ_ne_zero m))
  change _ % 3 = _ % 3 at r
  let x := (2*(2^j*y)-1)/3
  have b : 2*(2^j*y) = 1 + 3*x := by unfold x; omega
  rw [b, pow_succ' 3] at h
  refine ⟨x,j,by omega,?_,k,?_⟩
  · exact Nat.ModEq.mul_left_cancel' (by decide : 3 ≠ 0) (Nat.ModEq.add_left_cancel' 1 h)
  · unfold T; split <;> omega

theorem receive {x y e : ℕ} (n : ℕ) (o : x%2=1) (g : T x = 2^e*y) :
    3 * rho n x / (2:ℝ)^(e+1) ≤ rho (n+1) y := by
  have eq : 2*(2^e*y)=3*x+1 := by rw [←g]; unfold T; split <;> omega
  have px : 0 < (x:ℝ) := by exact_mod_cast (show 0<x by omega)
  have py : 0 < (y:ℝ) := by
    have : 0<y := by by_contra! z; rw [show y=0 by omega,mul_zero] at eq; omega
    exact_mod_cast this
  have chain (j : ℕ) : PeriodMoment.v (n+1) (2^j*y) ≤ PeriodMoment.v (n+1) y := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ',mul_assoc]
      exact (PeriodPath.even _ _).trans ih
  have f := PeriodPath.move n x
  rw [o,g,Q1PortBudget.stepWeight,if_neg (show x%2 ≠ 0 by omega)] at f
  have b := f.trans (chain e)
  have z : 2*((2:ℝ)^e*y)=3*x+1 := by exact_mod_cast eq
  unfold PeriodMoment.v at b
  rw [←z] at b
  rw [pow_succ']
  field_simp at b ⊢
  linarith only [b]

theorem lower {x y e k : ℕ} (n : ℕ) (o : x%2=1) (g : T x = 2^e*y)
    (h : e+1 ≤ k) : 3 * rho n x / (2:ℝ)^k ≤ rho (n+1) y :=
  (div_le_div_of_nonneg_left (mul_nonneg (by norm_num) (StreamEdge.pos n x))
    (by positivity) (pow_le_pow_right₀ (by norm_num) h)).trans (receive n o g)

theorem small (n y : ℕ) (u : y%3 ≠ 0) : (3/16:ℝ)^n ≤ rho n y := by
  induction n generalizing y with
  | zero => rw [pow_zero, PeriodPath.init]
  | succ n ih =>
    obtain ⟨x,o,r,s⟩ := Q2Triangle.parent u
    have b : 3 * rho n x / (2:ℝ)^4 ≤ rho (n+1) y := by
      rcases s with s | s | s | s
      · exact lower (e:=0) n o (by simpa using s) (by decide)
      · exact lower (e:=1) n o (by simpa using s) (by decide)
      · exact lower (e:=2) n o s (by decide)
      · exact lower (e:=3) n o s (by decide)
    rw [pow_succ]
    linarith only [ih x r,b]

theorem large {m a n y : ℕ} {c : ℝ} (u : y%3 ≠ 0)
    (cyl : ∀ x : ℕ, x ≡ a [MOD 3^m] → c ≤ rho n x) :
    3 * c / (2:ℝ)^(2*3^m) ≤ rho (n+1) y := by
  obtain ⟨x,e,o,r,l,b⟩ := lift m a y u
  apply le_trans _ (lower n o b l)
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (cyl x r) (by norm_num))
    (by positivity)

theorem floor {m a : ℕ} {c : ℝ}
    (cyl : ∀ n ≥ m, ∀ x : ℕ, x ≡ a [MOD 3^m] → c ≤ rho n x) :
    PeriodFloor.Floor (min ((3/16:ℝ)^m) (3*c / (2:ℝ)^(2*3^m))) := by
  intro n y u
  by_cases h : n ≤ m
  · exact (min_le_left ..).trans ((pow_le_pow_of_le_one (by norm_num)
      (by norm_num : (3/16:ℝ) ≤ 1) h).trans (small n y u))
  cases n with
  | zero => omega
  | succ n => exact (min_le_right ..).trans (large u (cyl n (by omega)))

theorem uniform (cyl : ∃ m a : ℕ, ∀ n ≥ m, ∀ y : ℕ,
    y ≡ a [MOD 3^m] → 1/4 ≤ rho n y) :
    ∃ c : ℝ, 0 < c ∧ PeriodFloor.Floor c := by
  obtain ⟨m,a,h⟩ := cyl
  exact ⟨_, lt_min (by positivity) (by positivity), floor h⟩

#print axioms lift
#print axioms receive
#print axioms small
#print axioms large
#print axioms floor
#print axioms uniform

#print axioms cover
end
end UnitCylinder
