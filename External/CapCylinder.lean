import CapMean
import CapSix
import UnitCylinder
import UnitBudgetCut

/-! A finite positive cylinder for a common cutoff reaches every
ternary unit via a bounded initial exponent. -/
namespace CapCylinder
open Finset UnitWord UnitBudgetWords UnitTail CapMean StreamEdge CrossScale
noncomputable section

def branch (n V e : ℕ) := (cube n V).image (List.cons e)

theorem branch_sub {n V e : ℕ} (p : 0<e) (l : e≤V) :
    branch n V e ⊆ cube (n+1) V := by
  intro w hw
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hw
  obtain ⟨a,b⟩ := mem_cube.mp hu
  apply mem_cube.mpr
  exact ⟨by simp [a],fun z hz => (List.mem_cons.mp hz).elim
    (fun h => h.symm ▸ (show 0<e ∧ e≤V from ⟨p,l⟩)) (b z)⟩

theorem branch_eq {x y e : ℕ} (p : 0<e) (g : 2^e*y=3*x+1) (n V : ℕ) :
    op (branch n V e) (rho 0) y = 3/(2:ℝ)^e * value n V x := by
  rw [op,branch,sum_image (by intro v _ w _ h; exact (List.cons.inj h).2),value,op,mul_sum]
  apply sum_congr rfl
  intro w _
  rw [kernel_cons,kernel_single p,g,if_pos (by omega),show (3*x+1-1)/3=x by omega]

theorem lower {x y e d V : ℕ} (p : 0<e) (g : 2^e*y=3*x+1)
    (l : e≤d) (t : d≤V) (n : ℕ) :
    3/(2:ℝ)^d * value n V x ≤ value (n+1) V y := by
  have u := UnitBudgetCut.subset (branch_sub (n:=n) p (l.trans t)) 0 y
  rw [branch_eq p g] at u
  exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by norm_num)
    (by positivity) (pow_le_pow_right₀ (by norm_num) l)) (CapMean.nonneg ..)).trans u

theorem large {m a V y n : ℕ} (u : y%3 ≠ 0) (l : 2*3^m ≤ V)
    {c : ℝ} (h : ∀ x : ℕ, x ≡ a [MOD 3^m] → c ≤ value n V x) :
    3/(2:ℝ)^(2*3^m) * c ≤ value (n+1) V y := by
  obtain ⟨x,e,o,r,b,g⟩ := UnitCylinder.lift m a y u
  have eq : 2^(e+1)*y=3*x+1 := by rw [pow_succ',mul_assoc,←g]; unfold T; split <;> omega
  exact (mul_le_mul_of_nonneg_left (h x r) (by positivity)).trans
    (lower (Nat.succ_pos _) eq b l n)

theorem short {V y : ℕ} (u : y%3 ≠ 0) (l : 6 ≤ V) (n : ℕ) :
    (3/64:ℝ)^n ≤ value n V y := by
  induction n generalizing y with
  | zero => simp [value,op,cube,kernel_nil,PeriodPath.init]
  | succ n ih =>
    have b := large (m:=1) (a:=1) (n:=n) (c:=(3/64:ℝ)^n) u l (fun x h => by
      change x%3=1 at h
      exact ih (by omega))
    rw [pow_succ']
    norm_num at b ⊢
    exact b

def Floor (c : ℝ) (B : ℕ) : Prop :=
  ∀ n V : ℕ, B*(n+1)^2 ≤ 2^V → ∀ y : ℕ, y%3 ≠ 0 → c ≤ value n V y

theorem cutoff {B n V d : ℕ} (h : max B (2^d)*(n+1)^2 ≤ 2^V) :
    B*(n+1)^2 ≤ 2^V ∧ d ≤ V := by
  have b : max B (2^d) ≤ max B (2^d)*(n+1)^2 :=
    Nat.le_mul_of_pos_right _ (by positivity)
  exact ⟨(Nat.mul_le_mul_right _ (le_max_left ..)).trans h,
    (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp ((le_max_right ..).trans (b.trans h))⟩

theorem uniform
    (cyl : ∃ m a B : ℕ, ∀ N V : ℕ, B*(N+1)^2 ≤ 2^V → ∀ n ≥ m, n ≤ N →
      ∀ y : ℕ, y ≡ a [MOD 3^m] → 1/4 ≤ value n V y) :
    ∃ c : ℝ, 0<c ∧ ∃ B : ℕ, 2^6 ≤ B ∧ Floor c B := by
  obtain ⟨m,a,B,h⟩ := cyl
  let d := max 6 (2*3^m)
  refine ⟨min ((3/64:ℝ)^m) (3/(2:ℝ)^(2*3^m)*(1/4)),
    lt_min (by positivity) (by positivity),max B (2^d),?_,?_⟩
  · exact (Nat.pow_le_pow_right (by decide : 0<2) (le_max_left 6 (2*3^m))).trans (le_max_right ..)
  intro n V g y u
  obtain ⟨p,t⟩ := cutoff g
  by_cases l : n ≤ m
  · exact (min_le_left ..).trans ((pow_le_pow_of_le_one (by norm_num)
      (by norm_num : (3/64:ℝ) ≤ 1) l).trans (short u ((le_max_left ..).trans t) n))
  cases n with
  | zero => omega
  | succ n =>
    exact (min_le_right ..).trans (large u ((le_max_right ..).trans t) (h _ V p n (by omega) (by omega)))

theorem avoid {c : ℝ} {B n V y : ℕ} (f : Floor c B) (b : 2^6 ≤ B)
    (l : B*(n+1)^2 ≤ 2^V) (o : y%2=1) (u : ¬3∣y) (w : ℕ) :
    ∃ e : ℕ, CapSix.valid y e ∧ CapSix.root y e ≠ w ∧ branch n V e ⊆ cube (n+1) V ∧
      3/64*c ≤ op (branch n V e) (rho 0) y := by
  obtain ⟨e,a,d⟩ := CapSix.avoid o u w
  have h := a
  obtain ⟨p,m,_,_,r,_,g,_⟩ := h
  have v : 6 ≤ V := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    (b.trans ((Nat.le_mul_of_pos_right _ (by positivity)).trans l))
  refine ⟨e,a,d,branch_sub p (m.trans v),?_⟩
  rw [branch_eq p g]
  have t : (2:ℝ)^e ≤ 64 :=
    (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) m).trans (by norm_num)
  exact (mul_le_mul_of_nonneg_left (f n V l _ (by omega : CapSix.root y e%3≠0))
    (by positivity)).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (by norm_num) (by positivity) t) (CapMean.nonneg ..))

#print axioms short
#print axioms uniform
#print axioms avoid
end
end CapCylinder

