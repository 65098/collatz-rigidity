import LoadGoal
import SyracuseSmooth
namespace StreamEdge
open Finset Classical CrossScale SyracuseBalance Erdos1135.Tao
noncomputable section
variable {x y m s : ℕ} {S : Finset ℕ}

def rho (s x : ℕ) : ℝ := 3^s*P s x
def band (x : ℕ) := x.log2/4
def depth (x : ℕ) := band x + 2
def index (x : ℕ) := depth (T x) - x%2
def mass (x : ℕ) := rho (depth x) x / x
def edge (x : ℕ) := rho (index x) x / ((x:ℝ)+1)

theorem pos (s x : ℕ) : 0 ≤ rho s x :=
  mul_nonneg (by positivity) ENNReal.toReal_nonneg

theorem ceiling (s x : ℕ) : rho s x ≤ 3^s :=
  (mul_le_mul_of_nonneg_left (SyracuseSmooth.one s x) (by positivity : (0:ℝ) ≤ 3^s)).trans (mul_one _).le

theorem nonneg (x : ℕ) : 0 ≤ edge x := div_nonneg (pos ..) (by positivity)

theorem even (y : ℕ) (p : 0<y) : edge (2*y) ≤ rho (depth y) (2*y) / (2*y:ℝ) := by
  have e : index (2*y) = depth y := by simp [index,T]
  unfold edge
  rw [e]
  exact div_le_div_of_nonneg_left (pos ..) (by positivity) (by push_cast;linarith)

theorem odd (a : T x = y) (b : x%2=1) :
    edge x + rho (depth y) (2*y) / (2*y:ℝ) ≤ mass y := by
  have t : 2*y=3*x+1 := by unfold T at a;split at a <;> omega
  have p : 0<y := by omega
  let s := band y + 1
  have u : depth y = s+1 := rfl
  have e : index x = s := by rw [index,a,b,u];omega
  have h := balance s (y:Z (s+1))
  have j : P s x ≤ ∑ z : Z s, if syracStep s z 1 = (y:Z (s+1)) then P s z else 0 := by
    have f := single_le_sum (f:=fun z : Z s => if syracStep s z 1 = (y:Z (s+1)) then P s z else 0)
      (fun z _ => by dsimp only;split;exact ENNReal.toReal_nonneg;exact le_rfl) (mem_univ (x:Z s))
    dsimp only at f
    have v : syracStep s (x:Z s) 1 = (y:Z (s+1)) := by rw [←SyracusePair.up s x b,a]
    rwa [if_pos v] at f
  have g : 3*rho s x + rho (depth y) (2*y) ≤ 2*rho (depth y) y := by
    unfold rho
    rw [u,pow_succ (3:ℝ) s,Nat.cast_mul,Nat.cast_ofNat]
    linarith only [mul_le_mul_of_nonneg_left j (by positivity : (0:ℝ)≤3^s),
      congrArg (fun r : ℝ => 3^s*r) h]
  have z : edge x ≤ 3*rho s x/(2*y:ℝ) := by
    unfold edge
    rw [e,div_le_div_iff₀ (by positivity) (by positivity)]
    have r : (2:ℝ)*y ≤ 3*((x:ℝ)+1) := by exact_mod_cast (show 2*y≤3*(x+1) by omega)
    linarith only [mul_le_mul_of_nonneg_left r (pos s x)]
  apply (add_le_add_left z _).trans
  rw [←add_div,mass,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right g (by positivity : (0:ℝ)≤y)]

theorem residual (y : ℕ) : rho (depth y) (2*y)/(2*y:ℝ) ≤ mass y := by
  let s := band y + 1
  have h := balance s (y:Z (s+1))
  have j : 0 ≤ ∑ z : Z s, if syracStep s z 1 = (y:Z (s+1)) then P s z else 0 := by
    apply sum_nonneg
    intro z _
    split
    · exact ENNReal.toReal_nonneg
    exact le_rfl
  have g : rho (depth y) (2*y) ≤ 2*rho (depth y) y := by
    unfold rho
    rw [show depth y=s+1 from rfl,Nat.cast_mul,Nat.cast_ofNat]
    linarith only [mul_le_mul_of_nonneg_left (show P (s+1) (2*y) ≤ 2*P (s+1) y by linarith)
      (by positivity : (0:ℝ)≤3^(s+1))]
  exact (div_le_div_of_nonneg_right g (by positivity : (0:ℝ) ≤ 2*y)).trans
    (by rw [mul_div_mul_left _ _ (by norm_num : (2:ℝ)≠0)];exact le_rfl)

theorem incoming (p : 0<y) (f : ∀ x ∈ S, T x = y) : ∑ x ∈ S, edge x ≤ mass y := by
  have a : ∑ x ∈ S, edge x ≤ edge (2*y) + ∑ x ∈ S.erase (2*y), edge x := by
    by_cases d : 2*y ∈ S
    · rw [add_sum_erase _ _ d]
    rw [erase_eq_of_notMem d]
    exact le_add_of_nonneg_left (nonneg _)
  apply a.trans
  rcases (S.erase (2*y)).eq_empty_or_nonempty with h|⟨x,b⟩
  · rw [h,sum_empty,add_zero]
    exact (even y p).trans (residual y)
  have q {i} (u : i ∈ S.erase (2*y)) : T i=y ∧ i%2=1 := by
    obtain ⟨e,r⟩ := mem_erase.mp u
    have t := f i r
    exact ⟨t,by unfold T at t;split at t <;> omega⟩
  have eq : S.erase (2*y) = {x} := by
    apply eq_singleton_iff_unique_mem.mpr
    refine ⟨b,?_⟩
    intro i v
    obtain ⟨g,l⟩ := q b
    obtain ⟨m,z⟩ := q v
    unfold T at g m
    split at g <;> split at m <;> omega
  rw [eq,sum_singleton,add_comm]
  exact (add_le_add le_rfl (even y p)).trans (odd (q b).1 (q b).2)
#print axioms incoming
end
end StreamEdge
