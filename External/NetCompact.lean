import NetGraph
namespace NetCompact
open Finset Classical CrossScale NetCharge NetSum NetBad NetGraph Filter Topology
noncomputable section
variable {P : ℕ → Prop}

theorem monotone (h : ∀ x, P (T x) ↔ P x) (s : ∀ x, P x → E x) : net P ≤ F := by
  let D := fun x => E x ∧ ¬P x
  have v : ∀ x, D (T x) ↔ D x := by intro x;unfold D;rw [NetBad.stable,h]
  have e : part D = fun x => part E x - part P x := by
    funext x
    by_cases p : P x
    · simp [part,D,p,s x p]
    simp [part,D,p]
  have u := NetCount.sign v
  rw [net,e,(paid E).tsum_sub (paid P)] at u
  exact sub_nonneg.mp u

def label (N x : ℕ) : Bool := decide (x ∈ winner N)

theorem extract (d : ℕ → ℕ) (w : Tendsto d atTop atTop) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ P : ℕ → Prop, (∀ x, P (T x) ↔ P x) ∧
      (∀ x, P x → E x) ∧ (∀ x, ∀ᶠ i in atTop, x ∈ winner (d (φ i)) ↔ P x) := by
  obtain ⟨a,φ,l,g⟩ := CompactSpace.tendsto_subseq (label ∘ d)
  let U := fun x => a x = true
  have u (x) : ∀ᶠ i in atTop, x ∈ winner (d (φ i)) ↔ U x := by
    have q : ∀ᶠ i in atTop, label (d (φ i)) x = a x :=
      (tendsto_pi_nhds.mp g x).eventually (isOpen_discrete {a x} |>.mem_nhds (Set.mem_singleton _))
    filter_upwards [q] with i y
    unfold U
    rw [←y,label,decide_eq_true_eq]
  have h (x) : U (T x) ↔ U x := by
    obtain ⟨i,⟨b,c⟩,z⟩ := (((u x).and (u (T x))).and
      ((w.comp l.tendsto_atTop).eventually (eventually_gt_atTop (max x (T x))))).exists
    rw [←b,←c]
    exact (feasible _).2.2.2 _ (lt_of_le_of_lt (le_max_left ..) z) (lt_of_le_of_lt (le_max_right ..) z)
  refine ⟨φ,l,U,h,?_,u⟩
  intro x p
  constructor
  · obtain ⟨i,f⟩ := (u x).exists
    exact Nat.pos_of_ne_zero fun e => (feasible _).2.1 (e ▸ (f.mpr p) : 0 ∈ winner (d (φ i)))
  rintro ⟨t,e⟩
  have z := (NetShift.stable h x t).mpr p
  rw [e] at z
  obtain ⟨i,f⟩ := (u 1).exists
  exact (feasible _).2.2.1 (f.mpr z)

theorem continuity {d : ℕ → ℕ} (u : ∀ x, ∀ᶠ i in atTop, x ∈ winner (d i) ↔ P x) :
    Tendsto (fun i => opt (d i)) atTop (𝓝 (net P)) := by
  let f := fun i => part (fun x => x ∈ winner (d i))
  have a (x) : Tendsto (fun i => f i x) atTop (𝓝 (part P x)) := by
    apply tendsto_nhds_of_eventually_eq
    filter_upwards [u x] with i g
    simp only [f,part,g]
  have b : ∀ᶠ i in atTop, ∀ x, ‖f i x‖ ≤ |charge x| := by
    filter_upwards with i x
    unfold f part
    split <;> simp
  apply (tendsto_tsum_of_dominated_convergence absolute a b).congr'
  filter_upwards with i
  rw [tsum_eq_sum (s:=winner (d i)) (fun x v => by simp [f,part,v])]
  exact sum_congr rfl fun x v => by simp [f,part,v]

theorem upper {b : ℝ} (v : F < b) : ∀ᶠ N in atTop, opt N < b := by
  by_contra z
  have r : ∃ᶠ N in atTop, b ≤ opt N := by
    intro a
    exact z (a.mono (fun _ y => lt_of_not_ge y))
  obtain ⟨d,w,y⟩ := extraction_of_frequently_atTop r
  obtain ⟨φ,_,U,h,s,u⟩ := extract d w.tendsto_atTop
  have q := continuity (d:=d ∘ φ) u
  exact v.not_ge ((ge_of_tendsto q (Eventually.of_forall (fun i => y (φ i)))).trans (monotone h s))

theorem limit : Tendsto opt atTop (𝓝 F) := by
  apply tendsto_order.mpr
  refine ⟨?_,fun _ b => upper b⟩
  intro b v
  filter_upwards [(paid E).hasSum.tendsto_sum_nat.eventually (lt_mem_nhds v)] with N j
  apply lt_of_lt_of_le j
  unfold part
  rw [←sum_filter]
  exact dominates (realSet _)
#print axioms limit
end
end NetCompact
