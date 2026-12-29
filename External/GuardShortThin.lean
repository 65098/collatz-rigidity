-- Lean 4.30.0-rc2. The alternative to short rich forests pays relative, not absolute, errors.
import GuardShortBands
namespace GuardShortThin
open GuardShortBands GuardBloomWindow GuardSourceTower GuardBloomCost Filter Classical
noncomputable section

def interval (i : ℕ) := Finset.Ico (2^i) (2^(i+1))
def Relative (E : ℕ → Finset ℕ) (b : ℕ → ℝ) :=
  ∀ᶠ i in atTop, ∀ h∈interval i, mass E h≤b i*mass DepthPool.pool h

theorem pay (g : ¬Big) {E : ℕ → Finset ℕ} {b : ℕ → ℝ}
    (s : Summable b) (a : Relative E b) : Summable (mass E) := by
  obtain ⟨C,t⟩ : ∃ C : ℝ, ∀ᶠ n in atTop, M (2*n)≤M n+C := by
    simpa only [Big,not_forall,not_frequently,not_lt] using g
  obtain ⟨N,u⟩ := eventually_atTop.mp t
  let f := fun i => ∑ h∈interval i, mass E h
  have p (i) : 0≤f i := Finset.sum_nonneg fun _ _ => by unfold mass;positivity
  have z : Summable f := by
    apply Summable.of_norm_bounded_eventually (s.abs.mul_right C)
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [a,eventually_ge_atTop N] with i l m
    rw [Real.norm_of_nonneg (p i)]
    have e := Finset.sum_le_sum (fun h v => (l h v).trans
      (mul_le_mul_of_nonneg_right (le_abs_self _) (by unfold mass;positivity)))
    rw [← Finset.mul_sum] at e
    apply e.trans
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    unfold interval
    rw [Finset.sum_Ico_eq_sub _ (Nat.pow_le_pow_right (by decide) (Nat.le_succ _)),pow_succ']
    exact sub_le_iff_le_add'.mpr (u _ (m.trans (Nat.lt_two_pow_self (n:=i)).le))
  have r (j : ℕ) : total E (2^j)=mass E 0+∑ i∈Finset.range j, f i := by
    induction j with
    | zero => simp [total]
    | succ j ih =>
      rw [Finset.sum_range_succ,← add_assoc,← ih]
      unfold f interval total
      rw [Finset.sum_Ico_eq_sub _ (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))]
      ring
  apply summable_of_sum_range_le (c:=mass E 0 + ∑' i, f i)
    (fun i => by unfold mass;positivity)
  intro j
  apply le_trans _ ((r j).le.trans (add_le_add le_rfl (z.sum_le_tsum _ (fun i _ => p i))))
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.lt_two_pow_self (n:=j)).le)
    (fun _ _ _ => by unfold mass;positivity)

theorem half {E : ℕ → Finset ℕ} (g : ¬Big)
    (v : ∀ᶠ h in atTop, (h.log2+1)^2*(E h).card≤(DepthPool.pool h).card) :
    Summable (mass E) := by
  have s : Summable (fun i : ℕ => 1/((i:ℝ)+1)^2) := rents
  apply pay g s
  obtain ⟨N,u⟩ := eventually_atTop.mp v
  filter_upwards [eventually_ge_atTop N] with i l h m
  obtain ⟨p,q⟩ := Finset.mem_Ico.mp m
  have e := (Nat.log2_eq_iff ((Nat.two_pow_pos i).trans_le p).ne').mpr ⟨p,q⟩
  have z := u h ((l.trans (Nat.lt_two_pow_self (n:=i)).le).trans p)
  rw [e] at z
  unfold mass
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ (by positivity),mul_comm]
  exact_mod_cast z

theorem alternative (bad : ∃ x, 0<x ∧ ¬GateTest.Converges x)
    {A : ℕ → Finset ℕ} (s : Summable (mass A)) (w Q d R : ℕ) (p : 0<R)
    {E : ℕ → Finset ℕ} (v : ∀ᶠ h in atTop, (h.log2+1)^2*(E h).card≤(DepthPool.pool h).card) :
    (∃ᶠ h in atTop, Tight A w Q d R h) ∨
    (∀ᶠ k in atTop, ∃ h, GuardBloomBands.edge k≤h ∧ h<GuardBloomBands.edge (k+1) ∧
      GuardBloomBands.width h=k ∧ ∀ L : ℕ, 64≤L → L≤1024 →
      ∃ B D S I J, IslandPortSubgrid.Grid h L B D S I J ∧
        S⊆(BandGrid.kept E k h).filter (GuardBloomRich.Actor h (BandGrid.kept E k h)) ∧
        DepthEntropy.Costly L B (2^((if L=64 then 39 else L-32)*B)) D S I J ∧
        DepthEntropy.Costly L B (2^(h/256)) D S I J) := by
  by_cases g : Big
  · exact .inl (often g s w Q d R p)
  exact .inr (BandGrid.forced E (half g v) bad)
#print axioms pay
#print axioms half
#print axioms alternative
end
end GuardShortThin
