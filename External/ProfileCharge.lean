import NetSum
import PeriodSources

/-! Compress the net charge along the doubling ray at an odd destination. -/
namespace ProfileCharge
open NetCharge StreamEdge StreamPush CrossScale Q1Retention Finset Filter Topology
noncomputable section
variable {x y : ℕ}

def beta (y : ℕ) : ℝ := ∑' e : ℕ, charge (2^e*y)

theorem injective (p : 0<y) : Function.Injective (fun e : ℕ => 2^e*y) := by
  intro i j h
  exact (pow_right_strictMono₀ (by decide : (1:ℕ)<2)).injective (Nat.eq_of_mul_eq_mul_right p h)

theorem paid (p : 0<y) : Summable (fun e : ℕ => charge (2^e*y)) := by
  apply Summable.of_norm_bounded (NetSum.absolute.comp_injective (injective p))
  intro e
  simp

theorem cap (p : 0<x) : mass x ≤ 9*(3/16:ℝ)^(band x) := by
  have r := (StreamMix.bounds p rfl).1
  rw [pow_mul] at r
  have t : (16:ℝ)^(band x) ≤ x := by exact_mod_cast r
  unfold mass depth
  apply (div_le_div_of_nonneg_right (StreamEdge.ceiling _ _) (by positivity : (0:ℝ)≤x)).trans
  apply (div_le_div_of_nonneg_left (by positivity) (by positivity) t).trans
  rw [pow_add,div_pow]
  exact le_of_eq (by ring)

theorem vanish (p : 0<y) : Tendsto (fun e : ℕ => mass (2^e*y)) atTop (𝓝 0) := by
  have g : Tendsto (fun e : ℕ => band (2^e*y)) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop (4*b)] with e he
    have d : e ≤ (2^e*y).log2 :=
      (Nat.le_log2 (by positivity)).mpr (Nat.le_mul_of_pos_right _ p)
    unfold band
    omega
  have u := ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 3/16) (by norm_num)).comp g).const_mul 9
  rw [mul_zero] at u
  exact squeeze_zero (fun _ => StreamPush.nonneg _) (fun _ => cap (by positivity)) u

def row (y e : ℕ) := (parents (2^e*y)).erase (2*(2^e*y))

theorem member (x y e : ℕ) : x ∈ row y e ↔ x%2=1 ∧ T x = 2^e*y := by
  rw [row,mem_erase,parent]
  unfold T
  split <;> omega

theorem step (y e : ℕ) : amount (row y e) =
    charge (2^e*y) + mass (2^e*y) - mass (2^(e+1)*y) := by
  have a : 2*(2^e*y) ∈ parents (2^e*y) := (parent ..).mpr (by simp [T])
  unfold row charge amount
  rw [pow_succ',mul_assoc,←add_sum_erase _ mass a]
  ring

theorem finite (y n : ℕ) : (∑ e ∈ range n, amount (row y e)) =
    (∑ e ∈ range n, charge (2^e*y)) + mass y - mass (2^n*y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,sum_range_succ,ih,step]
    ring

theorem rows (p : 0<y) : HasSum (fun e => amount (row y e)) (beta y + mass y) := by
  apply (hasSum_iff_tendsto_nat_of_nonneg (f:=fun e => amount (row y e))
    (fun e => sum_nonneg (fun _ _ => StreamPush.nonneg _)) _).mpr
  simp_rw [finite]
  have t := (((paid p).hasSum.tendsto_sum_nat).add_const (mass y)).sub (vanish p)
  rwa [sub_zero] at t

def input (y x : ℕ) : ℝ := if x%2=1 ∧ S x=y then mass x else 0

theorem nonneg (y x : ℕ) : 0 ≤ input y x := by
  unfold input
  split
  · exact StreamPush.nonneg _
  · exact le_rfl

theorem covers (o : y%2=1) : (∃ e, x ∈ row y e) ↔ x%2=1 ∧ S x=y := by
  constructor
  · rintro ⟨e,h⟩
    obtain ⟨u,v⟩ := (member ..).mp h
    refine ⟨u,?_⟩
    rw [S,v]
    clear v h
    induction e with
    | zero => simpa using od y o
    | succ e ih => rw [pow_succ',mul_assoc,ev,ih]
  · rintro ⟨u,v⟩
    obtain ⟨e,h⟩ := PeriodSources.power (T x)
    exact ⟨e,(member ..).mpr ⟨u,h.trans (by rw [←v,S])⟩⟩

theorem exact_rows (o : y%2=1) (I : Finset ℕ) :
    ∑ x ∈ I.biUnion (row y), input y x = ∑ e ∈ I, amount (row y e) := by
  have d : (I:Set ℕ).PairwiseDisjoint (row y) := by
    intro i _ j _ ij
    apply disjoint_left.mpr
    intro x hx hz
    exact ij (injective (show 0<y by omega)
      (((member ..).mp hx).2.symm.trans ((member ..).mp hz).2))
  rw [sum_biUnion d]
  apply sum_congr rfl
  intro e _
  apply sum_congr rfl
  intro x hx
  exact if_pos ((covers o).mp ⟨e,hx⟩)

theorem incoming (o : y%2=1) : HasSum (input y) (beta y + mass y) := by
  have t := rows (show 0<y by omega)
  apply hasSum_of_isLUB_of_nonneg _ (nonneg y)
  constructor
  · rintro _ ⟨A,rfl⟩
    let V := A.filter (fun x => x%2=1 ∧ S x=y)
    have w : ∀ x ∈ V, ∃ e, x ∈ row y e :=
      fun _ hx => (covers o).mpr (mem_filter.mp hx).2
    choose! j hj using w
    have d : V ⊆ (V.image j).biUnion (row y) :=
      fun x hx => mem_biUnion.mpr ⟨j x,mem_image_of_mem _ hx,hj x hx⟩
    have eq : ∑ x ∈ A, input y x = ∑ x ∈ V, input y x := by
      refine (sum_subset (filter_subset _ _) ?_).symm
      intro x hx h
      exact if_neg (fun u => h (mem_filter.mpr ⟨hx,u⟩))
    change ∑ x ∈ A, input y x ≤ beta y + mass y
    rw [eq]
    apply (sum_le_sum_of_subset_of_nonneg d (fun x _ _ => nonneg y x)).trans
    rw [exact_rows o,←t.tsum_eq]
    exact t.summable.sum_le_tsum _ (fun e _ => sum_nonneg (fun _ _ => StreamPush.nonneg _))
  · intro b hb
    apply le_of_tendsto t.tendsto_sum_nat
    exact Eventually.of_forall fun n => hb ⟨_,exact_rows o (range n)⟩

theorem balance (o : y%2=1) : beta y = (∑' x, input y x) - mass y := by
  rw [(incoming o).tsum_eq,add_sub_cancel_right]

#print axioms paid
#print axioms rows
#print axioms incoming
#print axioms balance
end
end ProfileCharge
