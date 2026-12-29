import FuseCount
namespace FuseFamily
open Finset Classical CrossScale FuseCount FuseLimit Filter Topology
noncomputable section

abbrev Tags := Finset (ℕ × ℕ)
def map (i : ℕ × ℕ) (y : ℕ) := 3^i.1*y+i.2
def together (F : Tags) (s y : ℕ) := ∀ i ∈ F, run y s = run (map i y) s
def rate (F : Tags) (s : ℕ) := ∑ i ∈ F, miss s (i.1,i.2)
def gap (F : Tags) (s y : ℕ) : ℝ := if together F s y then 0 else 1

theorem decay (F : Tags) : Tendsto (rate F) atTop (𝓝 0) := by
  have g := tendsto_finset_sum F (fun (i : ℕ × ℕ) _ => limit (i.1,i.2))
  simpa [rate] using g

theorem nonneg (F : Tags) (s : ℕ) : 0 ≤ rate F s := sum_nonneg fun _ _ => pos _ _

theorem one (F : Tags) (s y : ℕ) :
    gap F s y ≤ ∑ i ∈ F, fail s y (map i y) := by
  have p (i : ℕ × ℕ) (_ : i ∈ F) : 0 ≤ fail s y (map i y) := by unfold fail;split <;> norm_num
  unfold gap
  split
  · exact sum_nonneg p
  rename_i u
  unfold together at u
  push Not at u
  obtain ⟨i,a,e⟩ := u
  exact le_trans (by rw [fail,if_neg e]) (single_le_sum p a)

theorem segment (F : Tags) (s x : ℕ) :
    ∑ i ∈ range (2^s), gap F s (x+i) ≤ 2^s*rate F s := by
  apply (sum_le_sum fun i _ => one F s (x+i)).trans
  unfold rate
  rw [sum_comm,mul_sum]
  exact sum_le_sum fun _ _ => affine ..

theorem long (F : Tags) (s m : ℕ) :
    ∑ y ∈ range (m*2^s), gap F s y ≤ (m:ℝ)*2^s*rate F s := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul,sum_range_add,Nat.cast_succ,add_mul,add_mul,one_mul]
    exact add_le_add ih (segment F s _)

theorem longShell {s k : ℕ} (F : Tags) (v : k ≤ s) :
    ∑ y ∈ range (3^s), gap F k y ≤ 2*3^s*rate F k := by
  let m := 3^s/2^k+1
  have r : 3^s ≤ m*2^k := by
    unfold m
    rw [Nat.succ_mul]
    have e := Nat.mod_add_div (3^s) (2^k)
    have t := Nat.mod_lt (3^s) (Nat.two_pow_pos k)
    rw [mul_comm (2^k)] at e
    omega
  have l : m*2^k ≤ 2*3^s := by
    unfold m
    rw [Nat.succ_mul,two_mul]
    exact Nat.add_le_add (Nat.div_mul_le_self ..)
      ((Nat.pow_le_pow_left (by decide : 2≤3) _).trans (Nat.pow_le_pow_right (by decide) v))
  apply le_trans _ ((long F k m).trans (mul_le_mul_of_nonneg_right
    (show (m:ℝ)*2^k ≤ 2*3^s by exact_mod_cast l) (nonneg F k)))
  apply sum_le_sum_of_subset_of_nonneg (range_mono r)
  intro y _ _
  unfold gap
  split <;> norm_num

theorem labels {F : Tags} {s y : ℕ} (g : together F s y) (i) (I : i ∈ F) :
    GateTest.Converges y ↔ GateTest.Converges (map i y) := by
  change (∃ t, run y t=1) ↔ ∃ t, run (map i y) t=1
  rw [WordCover.reach y s,WordCover.reach (map i y) s,g i I]
#print axioms longShell
end
end FuseFamily
