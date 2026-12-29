-- Lean 4.30.0-rc2. A finite tower in the joint pool with an arbitrarily large harmonic sum
-- from predecessors which themselves carry such towers. All separated pairs have the delay.
import StripHarmonic
namespace StripHarmonicTree
open StripHarmonic StripCousinPool GuardSourceTower Classical Filter CrossScale GateTest
noncomputable section
variable (K : ℕ → ℕ → ℕ → ℕ) (A : ℕ → ℕ) (R : ℝ)
def stage : ℕ → ℕ → Finset ℕ
  | 0 => pool K A
  | n+1 => fun j => (stage n j).filter (fun y => R < old (stage n) j y)

theorem sub (n j : ℕ) : stage K A R n j ⊆ pool K A j := by
  induction n with
  | zero => exact Finset.Subset.refl _
  | succ n ih => exact (Finset.filter_subset _ _).trans ih

theorem member {n j y} (v : y∈stage K A R n j) :
    y∈DepthPool.pool j ∧ j<(StripWidths.gap j y+1)^5 ∧ Converges y := by
  have p := (Finset.mem_sdiff.mp (sub K A R n j v)).1
  have e := (Finset.mem_inter.mp (Finset.mem_sdiff.mp p).1).2
  have z := Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp e).1).1
  refine ⟨z.1,?_,(Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp z.1).1).1).2.1.1.2.1⟩
  by_contra! b
  exact z.2 (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨z.1,b⟩))

theorem survives (bad : ∃ x, 0<x ∧ ¬Converges x) (va : IslandPortIterLog.Valid A) (n : ℕ) :
    ¬Summable (mass (stage K A R n)) := by
  induction n with
  | zero => exact StripCousinPool.survives K A bad va
  | succ n ih =>
    have p : large (stage K A R n) := fun _ _ v => (member K A R v).2.1
    have u : GuardBloomCost.Fits (stage K A R n) := fun j _ v =>
      GuardBloomCost.fitsPool j (member K A R v).1
    have b := ForestRich.remove ih (StripHarmonic.paid p u R)
    intro e
    apply b
    apply Summable.of_nonneg_of_le (fun i => by unfold mass;positivity) _ e
    intro i
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro y v
    obtain ⟨m,w⟩ := Finset.mem_sdiff.mp v
    exact Finset.mem_filter.mpr ⟨m,lt_of_not_ge fun a => w (Finset.mem_filter.mpr ⟨m,a⟩)⟩

theorem pair {n d j k y : ℕ} (v : y∈stage K A R n j)
    (l : k∈prior (stage K A R d) j y) :
    (∃ m t, run y m=run (y%2^(k+1)) t) ∧
    ∀ b≤k, 95*b≤j-k → ∀ m t, m≤j+1+(j-k+b) →
      t+(j+1+(j-k+b)-m)<2^((j-k+b)/96) → run y m≠run (y%2^(k+1)) t := by
  obtain ⟨u,⟨p,q⟩,e⟩ := Finset.mem_filter.mp l
  obtain ⟨M,z⟩ := (member K A R v).2.2
  obtain ⟨N,h⟩ := (member K A R e).2.2
  refine ⟨⟨M,N,z.trans h.symm⟩,?_⟩
  intro b a r m t g f
  exact StripCousinPool.delay K A (sub K A R _ _ v) (Finset.mem_range.mp u).le p q a r
    (Nat.mod_lt _ (Nat.two_pow_pos _))
    (Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega))) g f

theorem inherit {d j k l y : ℕ} (u : k<j) (p : far j k)
    (a : l∈prior (stage K A R d) k (y%2^(k+1))) :
    l∈prior (stage K A R d) j y := by
  obtain ⟨w,_,t⟩ := Finset.mem_filter.mp a
  have b := Finset.mem_range.mp w
  rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (Nat.succ_le_succ b.le))] at t
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (b.trans u),
    ⟨p.1.trans (by omega),p.2.trans (Nat.pow_le_pow_left (by omega) _)⟩,t⟩

theorem frequent (bad : ∃ x, 0<x ∧ ¬Converges x) (va : IslandPortIterLog.Valid A) (n : ℕ) :
    ∃ᶠ j in atTop, ∃ y∈stage K A R n j, R<old (stage K A R n) j y := by
  by_contra! h
  apply survives K A R bad va (n+1)
  apply summable_zero.congr_atTop
  filter_upwards [h] with j p
  have e : stage K A R (n+1) j = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro y m
    obtain ⟨a,b⟩ := Finset.mem_filter.mp m
    exact b.not_ge (p y a)
  simp [mass,e]

#print axioms survives
#print axioms pair
#print axioms inherit
#print axioms frequent
end
end StripHarmonicTree
