import TransferLimit
import Q1SyncTail
namespace Q3Transfer
open RankAudit RankAudit.Clock Finset Q2Audit Real Filter Topology
open scoped Classical
noncomputable section
variable {Y X b : ℕ → ℕ}

theorem vanishCost (s : ∀ᶠ n in atTop, Regime (Y n) (X n) (b n) n)
    (c : ∀ᶠ n in atTop, 3^(n+1)*X n ≤ 2^(2*(n+1))*Y n)
    (P : ℕ → Finset ℕ)
    (p : Tendsto (fun t => ((P t).card:ℝ)/2^t) atTop (𝓝 0))
    (f : ℕ → ℝ) (lo : ∀ n, 0 ≤ f n)
    (bound : ∀ t, ∀ᶠ n in atTop, f n ≤ earlyCost (Y n) (X n) (b n) (n+1) t +
       Regime.decay n + listCost (Y n) (X n) (b n) (n+1) t (P t)) :
    Tendsto f atTop (𝓝 0) := by
  apply tendsto_order.mpr
  refine ⟨fun v h => Eventually.of_forall fun n => h.trans_le (lo n),?_⟩
  intro ε e
  obtain ⟨t,ht⟩ := (p.eventually (gt_mem_nhds (show (0:ℝ) < ε/8 by positivity))).exists
  have h : rate t (1/2+2*(0:ℝ)) (P t) < ε := by
    unfold rate
    rw [mul_zero,add_zero,div_pow,one_pow]
    change ((P t).card:ℝ)/2^t < ε/8 at ht
    rw [←mul_div_assoc,mul_one,mul_div_assoc]
    linarith
  have u0 : Continuous (fun u : ℝ => rate t (1/2+2*u) (P t)) := by unfold rate;fun_prop
  have u1 : ∀ᶠ u in 𝓝[>] (0:ℝ), rate t (1/2+2*u) (P t) < ε :=
    (u0.continuousAt.eventually (gt_mem_nhds h)).filter_mono nhdsWithin_le_nhds
  have pp : ∀ᶠ u in 𝓝[>] (0:ℝ), 0 < u := self_mem_nhdsWithin
  have uu : ∀ᶠ u in 𝓝[>] (0:ℝ), u < 1/8 := eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (by norm_num))
  obtain ⟨u,hu,a,v⟩ := (u1.and (pp.and uu)).exists
  change 0 < u at a
  have l := ((earlyLimit s t).add Regime.tendDecay).add
    ((remLimit a).const_add (rate t (1/2+2*u) (P t)))
  rw [add_zero,add_zero,zero_add] at l
  have ti := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_ge_atTop (4*t/u))
  filter_upwards [s,c,bound t,ti,l.eventually (gt_mem_nhds hu)] with n sn cn fn tn ln
  have k : 4*(t:ℝ) ≤ u*n := by rw [mul_comm u]; exact (div_le_iff₀ a).mp tn
  exact lt_of_le_of_lt (fn.trans (add_le_add le_rfl
    ((shellBound _ a v.le sn k).trans (add_le_add le_rfl (feeBound sn cn u))))) ln

theorem breaks_zero (s : ∀ᶠ n in atTop, Regime (Y n) (X n) (b n) n)
    (c : ∀ᶠ n in atTop, 3^(n+1)*X n ≤ 2^(2*(n+1))*Y n) :
    Tendsto (fun n => (shell (Y n) (X n) (b n) (n+1)).breakCost) atTop (𝓝 0) := by
  refine vanishCost s c badAdd Q1Sync.badAdd_limit _
    (fun _ => Window.cost_nonneg fun _ _ => Nat.cast_nonneg _) ?_
  intro t
  filter_upwards [s] with n sn
  refine le_trans ?_ (add_le_add (add_le_add le_rfl (capBound sn)) le_rfl)
  unfold Window.breakCost earlyCost capCost listCost
  rw [←Window.cost_add,←Window.cost_add]
  refine Window.cost_mono fun y hy => ?_
  let T := tree y (X n) (b n) (n+1)
  have g : ∑ x ∈ T, hits t (badAdd t) x = ((missAdd T t).card:ℝ) := by
    simp only [hits,add_iff,missAdd,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rw [g]
  exact_mod_cast breaks_le y (X n) (b n) (n+1) t (shell_odd hy)
end
end Q3Transfer
#print axioms Q3Transfer.vanishCost
#print axioms Q3Transfer.breaks_zero
