import FloorHits
import FloorDeadline

/-! A uniform deadline for all positive starting values. -/
namespace FloorAll
open Finset Filter Topology FloorRestart Q3ShellCount CrossScale
noncomputable section

def wait (k h b : ℕ) : Prop := ∀ j ≤ 10*h+18, 2^k ≤ run b j

def late (h k : ℕ) : Finset ℕ := by
  classical
  exact (box h).filter (wait k h)

def fee (k : ℕ) : ℝ := 10*(100*(ShellSharp.rate/2)^k +
  32000*RecordAntichain.C*k*(999/1000:ℝ)^k)

theorem deadline {k : ℕ} (r : 3≤k) (h : ℕ) :
    ((late h k).card:ℝ)/2^h ≤ fee k := by
  classical
  rw [div_le_iff₀ (by positivity)]
  refine lift (P:=wait k) (Q:=FloorDeadline.stays k) (by omega : 0<k)
    ?_ (fun _ a _ m => FloorDeadline.bound r a m) ?_ ?_ ?_ _ _
    (fun _ hb => mem_filter.mp hb)
  · intro j hj A m
    have z : A = ∅ := eq_empty_of_forall_notMem (by
      intro y hy
      exact (mem_Ico.mp (m y hy).1).2.not_ge
        ((Nat.pow_le_pow_right (by decide : 0<2) hj).trans ((m y hy).2 0 (by omega))))
    rw [z,card_empty,Nat.cast_zero]
    have := ShellSharp.rate_pos
    have := RecordAntichain.C_pos
    positivity
  · intro j hj y _ a m t ht
    have w := m (t+1) (by omega)
    rw [shift] at w
    simpa [T,a] using w
  · intro j _ y _ m t ht
    exact m t (by omega)
  intro j _ y _ a m t ht
  obtain ⟨u,i,z,n⟩ := triple (show 2^k ≤ y from m 0 (by omega)) a
  rcases t with _|t
  · exact i
  rcases t with _|t
  · exact z
  cases t with
  | zero => exact n
  | succ t =>
    rw [shift,shift,shift,u,←shift]
    exact m _ (by omega)

theorem fee_limit : Tendsto fee atTop (𝓝 0) := by
  have s := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num [ShellSharp.rate] : (0:ℝ) ≤ ShellSharp.rate/2)
    (by norm_num [ShellSharp.rate])).const_mul 100
  have p := tendsto_pow_const_mul_const_pow_of_lt_one 1
    (by norm_num : (0:ℝ) ≤ 999/1000) (by norm_num)
  have t := (s.add (p.const_mul (32000*RecordAntichain.C))).const_mul 10
  simp only [mul_zero,add_zero] at t
  apply t.congr'
  filter_upwards with k
  unfold fee
  ring

#print axioms deadline
#print axioms fee_limit
end
end FloorAll
