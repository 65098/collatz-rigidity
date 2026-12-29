import FloorAll

/-! The small-target estimate, including crossings during initial even steps. -/
namespace FloorAll
open Finset Filter Topology FloorRestart Q3ShellCount CrossScale
noncomputable section
variable {b h k : ℕ} {A E : Finset ℕ}

theorem pass (w : E ⊆ Ico (2^(k-1)) (2^k)) (a : 2^k ≤ b) :
    first k E b ↔ first k E (T b) := by
  constructor
  · rintro ⟨s,d,t⟩
    cases s with
    | zero => exact False.elim ((mem_Ico.mp (w d)).2.not_ge a)
    | succ s =>
      rw [shift] at d
      refine ⟨s,d,?_⟩
      intro j hj
      rw [←shift]
      exact t _ (by omega)
  rintro ⟨s,d,t⟩
  refine ⟨s+1,by rw [shift]; exact d,?_⟩
  intro j hj
  cases j with
  | zero => exact a
  | succ j =>
    rw [shift]
    exact t _ (by omega)

def allHits (h k : ℕ) (E : Finset ℕ) : Finset ℕ := by
  classical
  exact (box h).filter (first k E)

theorem source {c : ℝ} (r : 0<k) (w : E ⊆ Ico (2^(k-1)) (2^k))
    (a : (E.card:ℝ)/2^k ≤ c) (q : ∀ h : ℕ, ((hits h k E).card:ℝ)/2^h ≤ c)
    (h : ℕ) : ((allHits h k E).card:ℝ)/2^h ≤ 10*c := by
  classical
  have p := (by positivity : 0 ≤ (E.card:ℝ)/2^k).trans a
  rw [div_le_iff₀ (by positivity)]
  refine lift (P:=fun _ b => first k E b) (Q:=fun _ b => first k E b) r
    ?_ ?_ ?_ (fun _ _ _ _ t => t) ?_ _ _ (fun _ hb => mem_filter.mp hb)
  · intro j hj A m
    have d : A ⊆ E := by
      intro y hy
      obtain ⟨t,⟨s,e,v⟩⟩ := m y hy
      have l := (mem_Ico.mp t).2.trans_le
        (Nat.pow_le_pow_right (by decide : 0<2) hj)
      cases s with
      | zero => exact e
      | succ s => exact (l.not_ge (v 0 (by omega))).elim
    by_cases u : k=j+1
    · apply le_trans (Nat.cast_le.mpr (card_le_card d))
      apply le_trans ((div_le_iff₀ (by positivity)).mp a)
      rw [u,pow_succ]
      nlinarith [show 0 ≤ c*2^j by positivity]
    · have z : A = ∅ := eq_empty_of_forall_notMem (by
        intro y hy
        have e := (mem_Ico.mp (w (d hy))).1
        exact (mem_Ico.mp (m y hy).1).2.not_ge
          ((Nat.pow_le_pow_right (by decide : 0<2) (show j+1 ≤ k-1 by omega)).trans e))
      rw [z,card_empty,Nat.cast_zero]
      positivity
  · intro j _ A m
    have d : A ⊆ hits j k E := fun _ hb => mem_filter.mpr (m _ hb)
    exact (Nat.cast_le.mpr (card_le_card d)).trans ((div_le_iff₀ (by positivity)).mp (q j))
  · intro j hj y hy o t
    have f := (Nat.pow_le_pow_right (by decide : 0<2) hj).trans (mem_Ico.mp hy).1
    simpa [T,o] using (pass w f).mp t
  intro j hj y hy o t
  have f := (Nat.pow_le_pow_right (by decide : 0<2) hj).trans (mem_Ico.mp hy).1
  obtain ⟨u,i,z,n⟩ := triple f o
  rw [pass w i,pass w z,pass w n,u]
  exact (pass w f).mp t

theorem uniform {ε : ℝ} (e : 0<ε) :
    ∃ K : ℕ, ∃ δ : ℝ, 0<δ ∧ ∀ k ≥ K, ∀ E : Finset ℕ,
      E ⊆ Ico (2^(k-1)) (2^k) → (E.card:ℝ)/2^k ≤ δ →
      ∀ h : ℕ, ((allHits h k E).card:ℝ)/2^h < ε := by
  have p : 0 < ε/20 := by positivity
  obtain ⟨K,δ,t,d⟩ := FloorNull.uniform p
  refine ⟨K+1,min δ (ε/20),lt_min t p,?_⟩
  intro k hk E w a h
  obtain ⟨u,v⟩ := le_min_iff.mp a
  exact (source (by omega : 0<k) w v
    (fun j => (d k (by omega) E w u j).le) h).trans_lt (by linarith)

theorem null {E : ℕ → Finset ℕ} (w : ∀ k, E k ⊆ Ico (2^(k-1)) (2^k))
    (a : Tendsto (fun k => ((E k).card:ℝ)/2^k) atTop (𝓝 0)) (h : ℕ → ℕ) :
    Tendsto (fun k => ((allHits (h k) k (E k)).card:ℝ)/2^(h k)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε e
  obtain ⟨K,δ,p,t⟩ := uniform e
  filter_upwards [eventually_ge_atTop K,a.eventually (gt_mem_nhds p)] with k hk r
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)]
  exact t k hk _ (w k) (le_of_lt r) (h k)

#print axioms source
#print axioms uniform
#print axioms null
end
end FloorAll
