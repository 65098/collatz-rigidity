import NetTree
namespace NetPeriod
open Finset Classical CrossScale StreamEdge SyracuseBalance Erdos1135.Tao
noncomputable section

def W (f : ℕ → ℝ) (x : ℕ) := ∑ i ∈ range x, f i
def centered (f : ℕ → ℝ) (p x : ℕ) := (if x%2=p then f x else 0) - 1/2

theorem bounded {f : ℕ → ℝ} {r : ℕ} (v : 0 < r)
    (h : Function.Periodic f r) (z : W f r = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |W f x| ≤ C := by
  have e : Function.Periodic (W f) r := by
    intro x
    unfold W
    rw [Nat.add_comm,sum_range_add]
    simp only [show ∑ i ∈ range r, f i = 0 from z,zero_add,Nat.add_comm r,h _]
  refine ⟨∑ i ∈ range r, |f i|,sum_nonneg (fun _ _ => abs_nonneg _),fun x => ?_⟩
  have a := e.nat_mul (x/r) (x%r)
  rw [Nat.cast_id,mul_comm,Nat.mod_add_div] at a
  rw [a]
  exact (abs_sum_le_sum_abs ..).trans
    (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.mod_lt x v).le) (fun _ _ _ => abs_nonneg _))

theorem parity {f : ℕ → ℝ} {r p : ℕ} (a : p ≤ 1) (v : r%2=1)
    (h : Function.Periodic f r) (z : W f r = r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |W (centered f p) x| ≤ C := by
  apply bounded (r:=r+r) (by omega)
  · intro x
    unfold centered
    rw [←Nat.add_assoc,h,h,show (x+r+r)%2=x%2 by omega]
  unfold W
  rw [sum_range_add,←sum_add_distrib]
  have d (x : ℕ) : centered f p x + centered f p (r+x) = f x - 1 := by
    unfold centered
    rw [Nat.add_comm r,h]
    split <;> split <;> first | ring1 | omega
  simp only [d,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,mul_one]
  exact sub_eq_zero.mpr z

theorem total (m : ℕ) : W (rho m) (3^m) = ↑(3^m:ℕ) := by
  have u : ∑ z : Z m, P m z = 1 := by
    unfold P syracPMFMassVector
    rw [←ENNReal.toReal_sum (fun _ _ => PMF.apply_ne_top _ _)]
    have v := PMF.tsum_coe (syracPMF m)
    rw [tsum_fintype] at v
    rw [v]
    simp
  have e : ∑ i ∈ range (3^m), P m i = ∑ z : Z m, P m z := by
    apply sum_bij' (fun (i : ℕ) _ => (i : Z m)) (fun z _ => z.val)
    · intros;exact mem_univ _
    · intros;exact mem_range.mpr (ZMod.val_lt _)
    · intro i a;rw [ZMod.val_natCast,Nat.mod_eq_of_lt (mem_range.mp a)]
    · intro z _;exact ZMod.natCast_zmod_val z
    · intros;rfl
  unfold W rho
  rw [←mul_sum,e,u,mul_one]
  push_cast;rfl

theorem fixed (m : ℕ) {p : ℕ} (a : p ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |W (centered (rho m) p) x| ≤ C := by
  apply parity (r:=3^m) a _ _ (total m)
  · rw [Nat.pow_mod];simp
  intro x
  unfold rho
  rw [Nat.cast_add,ZMod.natCast_self,add_zero]
#print axioms fixed
end
end NetPeriod
