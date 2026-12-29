import ScaleLimit

/-!
First-hit layers of the tree rooted at 1 for the shortcut map.
The only correction in the positive-time recurrence is the return edge 1 → 2.
-/
namespace TreeBalance
open Finset Classical CrossScale NetCharge NetSum StreamEdge StreamPush GateTest Filter Topology
noncomputable section

/-- Vertices reaching 1 no later than time t, including 1 itself. -/
def stage : ℕ → Finset ℕ
  | 0 => {1}
  | t+1 => insert 1 (pre (stage t))

/-- Vertices first reaching 1 at time t. -/
def layer : ℕ → Finset ℕ
  | 0 => {1}
  | t+1 => stage (t+1) \ stage t

def W (t : ℕ) : ℝ := amount (layer t)

theorem mem_stage (x t : ℕ) : x ∈ stage t ↔ ∃ j ≤ t, run x j = 1 := by
  induction t generalizing x with
  | zero => simp [stage, run]
  | succ t ih =>
    rw [stage, mem_insert, inverse, ih]
    have step (j : ℕ) : run x (j+1) = run (T x) j := by
      rw [Nat.add_comm j 1, Clock24.shifted]
      rfl
    constructor
    · rintro (rfl | ⟨j,h,e⟩)
      · exact ⟨0,Nat.zero_le _,rfl⟩
      · exact ⟨j+1,Nat.succ_le_succ h,(step j).trans e⟩
    · rintro ⟨j,h,e⟩
      cases j with
      | zero => exact Or.inl e
      | succ j => exact Or.inr ⟨j,Nat.le_of_succ_le_succ h,(step j).symm.trans e⟩

theorem mem_layer (x t : ℕ) :
    x ∈ layer t ↔ run x t = 1 ∧ ∀ i < t, run x i ≠ 1 := by
  cases t with
  | zero => simp [layer, run]
  | succ t =>
    rw [layer, Finset.mem_sdiff, mem_stage, mem_stage]
    constructor
    · rintro ⟨⟨j,h,e⟩,g⟩
      have a : ¬j ≤ t := fun v => g ⟨j,v,e⟩
      rw [show j=t+1 by omega] at e
      exact ⟨e,fun i u p => g ⟨i,by omega,p⟩⟩
    · rintro ⟨e,g⟩
      exact ⟨⟨t+1,le_rfl,e⟩,fun ⟨i,u,p⟩ => g i (by omega) p⟩

theorem grows : Monotone stage := by
  intro i j h x m
  obtain ⟨a,b,c⟩ := (mem_stage x i).mp m
  exact (mem_stage x j).mpr ⟨a,b.trans h,c⟩

theorem boundary (t : ℕ) :
    W (t+1) = (∑ y ∈ stage t, charge y) + if t=0 then mass 1 else 0 := by
  have s := sum_sdiff (f:=mass) (show stage t ⊆ stage (t+1) from grows (Nat.le_succ t))
  have u : W (t+1) + amount (stage t) = amount (stage (t+1)) := by
    unfold W amount
    rw [layer]
    exact s
  rw [account]
  have h : amount (stage (t+1)) = amount (pre (stage t)) + if t=0 then mass 1 else 0 := by
    rw [stage]
    split
    · next e =>
        subst t
        have p : 1 ∉ pre (stage 0) := by rw [inverse,stage,mem_singleton]; decide
        rw [amount, sum_insert p, add_comm]
        rfl
    · next e =>
        have p : 1 ∈ pre (stage t) := by
          rw [inverse,mem_stage]
          exact ⟨1,by omega,rfl⟩
        rw [insert_eq_of_mem p, add_zero]
  linarith only [h,u]

theorem increment {t : ℕ} (ht : 0<t) :
    W (t+1) - W t = (∑ y ∈ layer t, charge y) - if t=1 then mass 1 else 0 := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ht)
  have e := sum_sdiff (f:=charge) (show stage s ⊆ stage (s+1) from grows (Nat.le_succ s))
  rw [boundary (s+1), boundary s, layer]
  simp only [Nat.succ_ne_zero, if_false, Nat.succ.injEq]
  linarith only [e]
/-- Only residue 2 modulo 3 contributes an odd parent. -/
theorem expand (y : ℕ) :
    charge y = mass (2*y) - mass y +
      if y%3=2 then mass ((2*y-1)/3) else 0 := by
  unfold charge amount
  by_cases h : y%3=2
  · have p : parents y = insert ((2*y-1)/3) {2*y} := by
      ext x
      rw [parent, mem_insert, mem_singleton]
      unfold T
      split <;> omega
    have a : (2*y-1)/3 ∉ ({2*y} : Finset ℕ) := by rw [mem_singleton]; omega
    rw [p,sum_insert a,sum_singleton,if_pos h]
    ring
  · have p : parents y = {2*y} := by
      ext x
      rw [parent,mem_singleton]
      unfold T
      split <;> omega
    rw [p,sum_singleton,if_neg h,add_zero]

theorem recurrence {t : ℕ} (ht : 0<t) :
    W (t+1) - W t = (∑ y ∈ layer t, (mass (2*y) - mass y +
      if y%3=2 then mass ((2*y-1)/3) else 0)) - if t=1 then mass 1 else 0 := by
  simp only [increment ht,expand]

#print axioms recurrence
#print axioms increment

/-- Extend the increasing stages to exhaust ℕ without changing the sum of
charges restricted to convergent vertices. -/
private def cover (t : ℕ) := stage t ∪ ((range t).filter fun x => ¬Converges x)

private theorem exhaust : Tendsto cover atTop atTop := by
  apply tendsto_atTop_finset_of_monotone
  · intro i j h x m
    rcases mem_union.mp m with a|a
    · exact mem_union_left _ (grows h a)
    · obtain ⟨b,c⟩ := mem_filter.mp a
      exact mem_union_right _ (mem_filter.mpr ⟨range_mono h b,c⟩)
  intro x
  by_cases g : Converges x
  · obtain ⟨i,e⟩ := g
    exact ⟨i,mem_union_left _ ((mem_stage x i).mpr ⟨i,le_rfl,e⟩)⟩
  · exact ⟨x+1,mem_union_right _ (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_self x),g⟩)⟩

theorem limit : Tendsto W atTop (𝓝 (net Converges)) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  apply ((paid Converges).hasSum.comp exhaust).congr'
  filter_upwards [eventually_gt_atTop 0] with t h
  have eq : (cover t).filter Converges = stage t := by
    ext x
    rw [mem_filter,cover,mem_union,mem_filter]
    constructor
    · rintro ⟨a|a,g⟩
      · exact a
      · exact (a.2 g).elim
    · intro a
      obtain ⟨j,_,e⟩ := (mem_stage x t).mp a
      exact ⟨Or.inl a,⟨j,e⟩⟩
  change (∑ y ∈ cover t, part Converges y) = W (t+1)
  unfold part
  rw [←sum_filter,eq,boundary,if_neg (Nat.ne_of_gt h),add_zero]

def density : ℝ := 2 * net Converges / ScaleLog.D

theorem natural : Tendsto (ScaleCount.ratio Converges) atTop (𝓝 density) := by
  apply ScaleLimit.density
  exact fun x => (WordCover.reach x 1).symm

theorem exactRate : Tendsto W atTop (𝓝 (Real.log (4/3) / 2 * density)) := by
  have h : Real.log (4/3) / 2 * density = net Converges := by
    change ScaleLog.D / 2 * (2 * net Converges / ScaleLog.D) = net Converges
    have d := ScaleLog.pos.ne'
    field_simp
  rw [h]
  exact limit

theorem total : net Converges + NetBad.F = Real.log (4/3) / 2 := by
  let all : ℕ → Prop := fun _ => True
  have e : net Converges + NetBad.F = net all := by
    unfold NetBad.F net
    rw [←Summable.tsum_add (paid Converges) (paid NetBad.E)]
    apply tsum_congr
    intro x
    by_cases a : x=0
    · subst x
      simp [part, NetCharge.zero]
    have p : 0<x := Nat.pos_of_ne_zero a
    by_cases q : Converges x <;> simp [part,all,NetBad.E,p,q]
  have t : Tendsto (ScaleCount.ratio all) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 0] with n p
    simp [ScaleCount.ratio, NetCount.num, all, p.ne']
  have d := tendsto_nhds_unique t (ScaleLimit.density (P:=all) (fun _ => Iff.rfl))
  rw [eq_div_iff ScaleLog.pos.ne',one_mul] at d
  rw [e]
  change net all = ScaleLog.D / 2
  linarith only [d]

/-- Attaining the entire mass is still an open premise. -/
theorem criterion :
    Tendsto W atTop (𝓝 (Real.log (4/3) / 2)) ↔ ∀ x, 0<x → Converges x := by
  constructor
  · intro h
    have e := tendsto_nhds_unique limit h
    apply NetBad.equivalent.mp
    linarith only [total,e]
  intro h
  have z : NetBad.F = 0 := by
    have g : ∀ x, ¬NetBad.E x := fun x a => a.2 (h x a.1)
    simp [NetBad.F,net,part,g]
  rw [←total,z,add_zero]
  exact limit

#print axioms mem_layer
#print axioms natural
#print axioms exactRate
#print axioms criterion
end
end TreeBalance
