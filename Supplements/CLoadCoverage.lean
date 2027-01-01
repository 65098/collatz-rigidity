import LoadRate

/- Independent review of the scope of docs/counting/LOAD_BOUND.md, original definitions unchanged. -/
namespace LoadCoverageAudit
open Classical Finset CrossScale FloorVisits RapidWeights TimedClock

def Covers (M H : ℕ) : Prop :=
  ∀ z x : ℕ, x ∈ cell M H z → z ∈ targets H

theorem zeroClock (M H : ℕ) (p : 0 < M) (q : M ≤ H) : M ∈ cell M H M := by
  refine mem_filter.mpr ⟨mem_Ico.mpr ⟨le_rfl, by omega⟩,0,?_,rfl,q,?_⟩
  · unfold limit
    omega
  · intro i h
    omega

theorem sharp (M H : ℕ) (p : 0 < M) : Covers M H ↔ H ≤ 2*M := by
  constructor
  · intro cover
    by_contra! h
    have w := (mem_Icc.mp (cover M M (zeroClock M H p (by omega)))).1
    omega
  intro h z x hx
  obtain ⟨a,t,_,e,l,r⟩ := mem_filter.mp hx
  refine mem_Icc.mpr ⟨?_,l⟩
  cases t with
  | zero =>
    have u := (mem_Ico.mp a).1
    rw [run] at e
    omega
  | succ j =>
    have u := r j (Nat.lt_succ_self j)
    rw [run] at e
    unfold T at e
    split at e <;> omega

theorem counterexample :
    0 < (1:ℕ) ∧ (bits 1)^12 ≤ 4096 ∧ 4096 ≤ 2^RapidCut.bottom (bits 1) ∧
    1 ∈ cell 1 4096 1 ∧ 1 ∉ targets 4096 ∧ ¬Covers 1 4096 := by
  have eq : (bits 1)^12 = 4096 := by decide
  refine ⟨by decide,eq.le,eq ▸ ?_,zeroClock _ _ (by decide) (by decide),?_,?_⟩
  · exact LoadRate.fits (bits 1)
  · intro f
    have u := (mem_Icc.mp f).1
    omega
  · rw [sharp _ _ (by decide)]
    decide

theorem window {M H : ℕ} (w : LoadFiber.Window M H) : Covers M H := by
  have a := LoadFiber.ceiling w
  exact (sharp M H w.pos).mpr (by omega)

#print axioms sharp
#print axioms counterexample
#print axioms window
end LoadCoverageAudit
#print axioms LoadCoverageAudit.zeroClock
