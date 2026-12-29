import ScaleLog
namespace ScaleBlock
open Finset Classical CrossScale NetCount NetAverage ScaleCount Filter Topology
noncomputable section
variable {P : ℕ → Prop} {i n : ℕ} {d : ℕ → ℕ} {a : ℝ}

def block (P : ℕ → Prop) (i n : ℕ) := (num P ((i+1)*n)-num P (i*n))/n

theorem single (h : ∀ x, P (T x) ↔ P x) (u : Tendsto d atTop atTop)
    (v : Tendsto (fun n => ratio P (d n)) atTop (𝓝 a)) (p : 0 < i) :
    Tendsto (fun j => num P (i*d j)/d j) atTop (𝓝 (i*a)) := by
  have e := (((ScaleStable.all h p).comp u).add v).const_mul (i:ℝ)
  rw [zero_add] at e
  apply e.congr'
  filter_upwards [u.eventually (eventually_gt_atTop 0)] with j l
  simp only [Function.comp_def,sub_add_cancel,ratio,Nat.cast_mul]
  field_simp

theorem unit (h : ∀ x, P (T x) ↔ P x) (u : Tendsto d atTop atTop)
    (v : Tendsto (fun n => ratio P (d n)) atTop (𝓝 a)) (p : 0 < i) :
    Tendsto (fun j => block P i (d j)) atTop (𝓝 a) := by
  have l := (single h u v (Nat.succ_pos i)).sub (single h u v p)
  rw [Nat.cast_succ,add_mul,one_mul,add_sub_cancel_left] at l
  simpa only [block,sub_div] using l

theorem compare (P : ℕ → Prop) (p : 0 < i) (q : 0<n) :
    block P i n / ↑(i+1:ℕ) ≤ H P (i*n) ((i+1)*n) ∧
      H P (i*n) ((i+1)*n) ≤ block P i n / i := by
  let S := (Ico (i*n) ((i+1)*n)).filter P
  have e : H P (i*n) ((i+1)*n) = ∑ x ∈ S, (1:ℝ)/x := by unfold S;rw [sum_filter];rfl
  have g : block P i n = ∑ _x ∈ S, (1:ℝ)/n := by
    rw [block,NetCount.split _ (by rw [Nat.succ_mul];omega),sum_const,nsmul_eq_mul]
    unfold S;ring
  rw [g,e,sum_div,sum_div]
  constructor
  · apply sum_le_sum
    intro x v
    obtain ⟨l,r⟩ := mem_Ico.mp (mem_filter.mp v).1
    have z := (Nat.mul_pos p q).trans_le l
    rw [div_div]
    exact one_div_le_one_div_of_le (by positivity) (by rw [mul_comm];exact_mod_cast r.le)
  apply sum_le_sum
  intro x v
  have l := (mem_Ico.mp (mem_filter.mp v).1).1
  rw [div_div]
  exact one_div_le_one_div_of_le (by positivity) (by rw [mul_comm];exact_mod_cast l)

theorem partition (P : ℕ → Prop) (k n : ℕ) :
    ∑ i ∈ Ico (3*k) (4*k), H P (i*n) ((i+1)*n) = H P (3*(k*n)) (4*(k*n)) := by
  have e (i j : ℕ) (p : i≤j) : H P i j =
      (∑ x ∈ range j, NetShift.g P x) - ∑ x ∈ range i, NetShift.g P x :=
    sum_Ico_eq_sub _ p
  have g := sum_Ico_sub (fun i => ∑ x ∈ range (i*n), NetShift.g P x)
    (show 3*k ≤ 4*k by omega)
  rw [←mul_assoc,←mul_assoc,e _ _ (Nat.mul_le_mul_right n (by omega)),←g]
  exact sum_congr rfl (fun i _ => e _ _ (Nat.mul_le_mul_right _ (Nat.le_succ i)))
#print axioms compare
end
end ScaleBlock
