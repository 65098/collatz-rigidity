import SieveLimit

noncomputable section
open Finset RankAudit RankAudit.Clock Q2Audit Filter Topology
open scoped Classical
namespace Assembly

def Orders (V : Finset ℕ) : Prop :=
  ∀ u v : Multiset V, (u.map Subtype.val).prod = (v.map Subtype.val).prod ↔
    u.map (fun a => core a.val) = v.map (fun a => core a.val) ∧
    (u.map (fun a => a.val.factorization 3)).sum =
    (v.map (fun a => a.val.factorization 3)).sum

theorem retained {T : Finset ℕ} {P : ℕ} (h : Pos T) (hp : 3 ≤ P) (s : Sep P T) :
    Orders (large P T) := by
  let V := large P T
  have m (a : V) : a.val ∈ T := (mem_filter.mp a.property).1
  apply Q2Audit.allOrders (x:=fun a : V => a.val) (q:=fun a => core a.val)
    (v:=fun a => a.val.factorization 3)
  · intro a
    rw [mul_comm]
    exact (Nat.ordProj_mul_ordCompl_eq_self a.val 3).symm
  · exact fun a => Nat.not_dvd_ordCompl Nat.prime_three (h _ (m a)).ne'
  · intro a
    obtain ⟨p,pr,gt,dv⟩ := (mem_filter.mp a.property).2
    exact ⟨p,pr,fun e => (not_le_of_gt (lt_of_le_of_lt hp gt))
      (Nat.le_of_dvd (by decide) e), dv,fun b db => s _ (m b) _ (m a) p pr gt db dv⟩

def loss (w : Window) (P y : ℕ) :=
  ((w.rows y \ large P (w.rows y)).card : ℝ) / w.n y

theorem loss_eq (w : Window) (P : ℕ) : w.err (loss w P) = w.smoothCost P := by
  unfold Window.err Window.smoothCost Window.cost
  congr 1
  apply sum_congr rfl
  intro y _
  unfold loss smooth Window.n
  dsimp only
  rw [abs_of_nonneg (by positivity)]
  by_cases e : w.rows y = ∅
  · simp [e]
  · have hn : ((w.rows y).card : ℝ) ≠ 0 := by exact_mod_cast card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr e)
    field_simp

def bad (T : Finset ℕ) (ε : ℝ) : Prop :=
  ¬ ∃ V ⊆ T, ((T \ V).card : ℝ) < ε * T.card ∧ Orders V

def failMass (w : Window) (ε : ℝ) : ℝ :=
  w.cost fun y => if bad (w.rows y) ε then w.n y else 0

theorem bounded {w : Window} {P : ℕ} (g : w.Good P) (hp : 3 ≤ P)
    {ε : ℝ} (he : 0 < ε) : failMass w ε ≤ w.smoothCost P / ε := by
  rw [← loss_eq]
  apply le_trans _ (w.markov (loss w P) he)
  apply Window.cost_mono
  intro y hy
  split
  · rename_i h
    by_cases z : w.n y = 0
    · simp [z]
    have pos := (w.n_nonneg y).lt_of_ne (Ne.symm z)
    have l : ε ≤ |loss w P y| := by
      apply le_trans _ (le_abs_self _)
      rw [loss,le_div_iff₀ pos]
      by_contra! u
      exact h ⟨large P (w.rows y),filter_subset _ _,u,
        retained (g.2 y hy).1 hp (g.2 y hy).2⟩
    rw [if_pos l]
  · split <;> simp [w.n_nonneg y]

theorem typical {Y X b : ℕ → ℕ}
    (h : ∀ᶠ n in atTop, Regime (Y n) (X n) (b n) n)
    (tall : Tendsto (fun n : ℕ => ((n:ℝ)+1)/Real.log (Y n)) atTop (𝓝 0))
    {ε : ℝ} (he : 0 < ε) :
    Tendsto (fun n => failMass (shell (Y n) (X n) (b n) (n+1)) ε) atTop (𝓝 0) := by
  have a := ((tall.const_mul (56*Real.log 2)).add (Regime.tendDecay.const_mul 5)).div_const ε
  simp only [mul_zero,zero_add,zero_div] at a
  refine tendsto_const_nhds.squeeze' a (Eventually.of_forall fun n => ?_) (h.mono fun n hn => ?_)
  · apply Window.cost_nonneg
    intro y _
    split
    · exact Window.n_nonneg _ _
    · exact le_rfl
  · exact (bounded hn.good (cut_ge _).le he).trans (div_le_div_of_nonneg_right hn.bill he.le)
#print axioms typical
end Assembly
