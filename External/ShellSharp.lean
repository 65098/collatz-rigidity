import ShellSlopeCount
import RecordLong

/-! The 17:10 parity moment, with a rational tilt close to the
critical odd fraction. All numerical certificates use integer powers. -/
namespace ShellSharp
open scoped Classical
open Finset Clock24 CrossScale Q3ShellCount RecordLong
noncomputable section

def rate : ℝ := 193183/100000

theorem rate_pos : 0 < rate := by norm_num [rate]
theorem sharp : rate^20 < 2^19 := by norm_num [rate]

theorem tilt : (3:ℝ)^71 ≤ (17/10)^147 := by
  rw [div_pow,le_div_iff₀ (by positivity)]
  exact_mod_cast (by decide +kernel : (3:ℕ)^71 * 10^147 ≤ 17^147)

theorem cost : (27:ℝ)^147 ≤ (rate*10)^147 * 2^71 := by
  rw [show rate*10=193183/10000 by norm_num [rate],div_pow,
    div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  exact_mod_cast (by decide +kernel : (27:ℕ)^147 * 10000^147 ≤ 193183^147 * 2^71)

theorem price {h p A : ℕ} (a : 2^h ≤ A*3^p) :
    (27:ℝ)^h ≤ A*rate^h * (10^h*(17/10)^p) := by
  have g := rate_pos
  have u : (2:ℝ)^h ≤ A*3^p := by exact_mod_cast a
  have v : (1:ℝ) ≤ A := by
    have z : 0 < A := Nat.pos_of_mul_pos_right ((Nat.two_pow_pos h).trans_le a)
    exact_mod_cast z
  have b : ((2:ℝ)^h)^71 ≤ ((A:ℝ)*(17/10)^p)^147 := by
    apply (pow_le_pow_left₀ (by positivity) u 71).trans
    rw [mul_pow,mul_pow,←pow_mul,←pow_mul (17/10:ℝ),Nat.mul_comm p 71,Nat.mul_comm p 147,
      pow_mul,pow_mul]
    exact mul_le_mul (pow_le_pow_right₀ v (by decide))
      (pow_le_pow_left₀ (by positivity) tilt p) (by positivity) (by positivity)
  apply le_of_pow_le_pow_left₀ (by decide : (147:ℕ) ≠ 0) (by positivity)
  rw [←pow_mul,Nat.mul_comm h 147,pow_mul]
  apply (pow_le_pow_left₀ (by positivity) cost h).trans
  rw [mul_pow,←pow_mul (2:ℝ),Nat.mul_comm 71 h,pow_mul]
  apply (mul_le_mul_of_nonneg_left b (by positivity : (0:ℝ) ≤ ((rate*10)^147)^h)).trans_eq
  rw [←pow_mul,Nat.mul_comm 147 h,pow_mul,←mul_pow,mul_pow rate]
  ring

theorem segment {h A : ℕ} {E : Finset ℕ} (b : ∀ z ∈ E, 2^h ≤ A*3^odds z h)
    (m : ℕ) (l : E ⊆ Ico m (m+2^h)) : (E.card : ℝ) ≤ A*rate^h := by
  have g := rate_pos
  have u : (∑ z ∈ Ico m (m+2^h), (wt 17 10 z h:ℝ)) = 27^h := by
    rw [sum_Ico_eq_sum_range,Nat.add_sub_cancel_left]
    exact_mod_cast complete 17 10 m h
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ)<27^h)
  calc
    _ = ∑ _z ∈ E, (27:ℝ)^h := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ z ∈ E, A*rate^h*(wt 17 10 z h:ℝ) := by
      apply sum_le_sum
      intro z hz
      apply (price (b z hz)).trans
      have p := RecordLong.price (x:=z) (r:=h)
        (by decide : 0<10) (by decide : 10≤17) (le_refl (odds z h))
      push_cast at p
      exact mul_le_mul_of_nonneg_left p (by positivity)
    _ ≤ _ := by
      rw [←mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (sum_le_sum_of_subset_of_nonneg l (fun z _ _ => Nat.cast_nonneg _)).trans u.le

theorem heavy (h A : ℕ) : ((ShellPull.heavy h A).card : ℝ) ≤ A*rate^h := by
  apply segment (fun z hz => (mem_filter.mp hz).2) (2^h)
  rw [←mul_two,←pow_succ]
  exact filter_subset ..

theorem two_periods {h : ℕ} {E : Finset ℕ} (b : ∀ z ∈ E, 2^h ≤ 2*3^odds z h)
    (l : ∀ z ∈ E, z < 2^(h+1)) : (E.card : ℝ) ≤ 4*rate^h := by
  have a := segment (h:=h) (A:=2) (E:=E.filter (fun z => z < 2^h))
    (fun z hz => b z (mem_filter.mp hz).1) 0 (by
      intro z hz
      rw [zero_add]
      exact mem_Ico.mpr ⟨Nat.zero_le _, (mem_filter.mp hz).2⟩)
  have c := segment (h:=h) (A:=2) (E:=E.filter (fun z => ¬z < 2^h))
    (fun z hz => b z (mem_filter.mp hz).1) (2^h) (by
      intro z hz
      rw [←mul_two,←pow_succ]
      exact mem_Ico.mpr ⟨le_of_not_gt (mem_filter.mp hz).2,l z (mem_filter.mp hz).1⟩)
  rw [←card_filter_add_card_filter_not (s:=E) (fun z => z<2^h),Nat.cast_add]
  push_cast at a c
  linarith only [a,c]

theorem step {x : ℕ} (g : Function.Injective (run x)) (h : ℕ) :
    ((RecordEarly.spine x (h+1)).card:ℝ) ≤ (RecordEarly.spine x h).card + 4*rate^h := by
  let U := RecordEarly.spine x (h+1)
  let E := U.filter fun z => 2^h ≤ run z h
  have hi (z) (hz : z ∈ U) : z < 2^(h+1) := (mem_Ico.mp (mem_filter.mp hz).1).2
  have r := two_periods (h:=h) (E:=E) (by
    intro z hz
    obtain ⟨u,p⟩ := mem_filter.mp hz
    apply p.trans
    by_cases b : z<2^h
    · have := PeriodSite.endpoint b
      omega
    exact (Q3ShellCount.top (mem_Ico.mpr ⟨le_of_not_gt b,hi z u⟩)).le)
    (fun z hz => hi z (mem_filter.mp hz).1)
  have s : (U \ E).card ≤ (RecordEarly.spine x h).card := by
    apply card_le_card_of_injOn (fun z => run z h)
    · intro z hz
      obtain ⟨a,b⟩ := mem_sdiff.mp hz
      obtain ⟨u,j,t⟩ := mem_filter.mp a
      exact mem_filter.mpr ⟨mem_Ico.mpr
        ⟨Q1SparseRun.positive z (mem_Ico.mp u).1 _,
          lt_of_not_ge fun e => b (mem_filter.mpr ⟨a,e⟩)⟩,j+h,by rw [Clock24.shifted,t]⟩
    intro z hz w hw e
    obtain ⟨j,t⟩ := (mem_filter.mp (mem_sdiff.mp hz).1).2
    obtain ⟨i,q⟩ := (mem_filter.mp (mem_sdiff.mp hw).1).2
    dsimp at e
    rw [t,q,←Clock24.shifted,←Clock24.shifted] at e
    rw [t,q,Nat.add_right_cancel (g e)]
  have a := card_sdiff_add_card_eq_card (show E ⊆ U from filter_subset ..)
  change (U.card:ℝ) ≤ _
  rw [←a,Nat.cast_add]
  exact add_le_add (Nat.cast_le.mpr s) r

theorem cumulative {x : ℕ} (g : Function.Injective (run x)) (h : ℕ) :
    ((RecordEarly.spine x h).card:ℝ) ≤ 5*rate^h := by
  induction h with
  | zero => simp [RecordEarly.spine]
  | succ h ih =>
    apply (step g h).trans
    rw [pow_succ]
    have p := pow_nonneg rate_pos.le h
    have t : 9 ≤ 5*rate := by norm_num [rate]
    linarith only [ih,mul_le_mul_of_nonneg_left t p]

theorem spine {x : ℕ} (g : Function.Injective (run x)) (h : ℕ) :
    ((RecordEarly.spine x (h+1)).card:ℝ) ≤ 10*rate^h := by
  apply (step g h).trans
  linarith only [cumulative g h,pow_nonneg rate_pos.le h]

open ShellSlope in
theorem shell {x h L : ℕ} {U : Finset ℕ} (l : 0<L) (p : 0<x)
    (g : Function.Injective (run x)) (b : U ⊆ box h) (a : ∀ z ∈ U, candidate L x z) :
    (U.card:ℝ) ≤ 11*((h:ℝ)+1)^3*(width L h:ℝ)*rate^h := by
  have t := Nat.cast_le (α:=ℝ) |>.mpr (ShellSlope.shell l p g b a)
  push_cast at t
  have e : (1:ℝ) ≤ width L h := by
    exact_mod_cast (show 1 ≤ width L h from Nat.two_pow_pos _)
  have r := rate_pos
  have d : (h:ℝ)*width L h+1 ≤ (h+1)*width L h := by linarith only [e]
  apply t.trans
  have u := mul_le_mul (mul_le_mul_of_nonneg_left (spine g h)
    (sq_nonneg ((h:ℝ)+1))) d (by positivity) (by positivity)
  have k := one_le_pow₀ (show (1:ℝ) ≤ (h:ℝ)+1 by simp) (n:=3)
  have m := mul_le_mul_of_nonneg_right k
    (show (0:ℝ) ≤ (width L h:ℝ)*rate^h by positivity)
  linarith only [u,m,heavy h (width L h)]

theorem exponent : rate^1999 < 2^1899 := by
  rw [rate,div_pow,div_lt_iff₀ (by positivity)]
  exact_mod_cast (by decide +kernel : (193183:ℕ)^1999 < 2^1899 * 100000^1999)

#print axioms exponent
#print axioms sharp
#print axioms heavy
#print axioms spine
#print axioms shell
end
end ShellSharp
