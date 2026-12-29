import TimedMinimum
namespace TimedExact
open Finset Classical CrossScale Filter Topology GateTest GridVisit TimedClock TimedMinimum
noncomputable section
variable {M x J : ℕ}

def bad (M : ℕ) := (Ico M (2*M)).filter fun x => ¬Converges x
def fail (M J : ℕ) := (Ico M (2*M)).filter fun x => ¬visits 32 J x

theorem hits (a : x ∈ Ico M (2*M)) (e : x ∉ unresolved M) (p : 0<M)
    (v : limit M ≤ J) : Converges x ↔ visits 32 J x := by
  refine ⟨?_,sound safe⟩
  rintro ⟨t,g⟩
  obtain ⟨i,u,h⟩ := (allThresholds a e 1).mp ⟨t,g.le⟩
  exact ⟨i,u.trans v,GateTest.pos _ _ (p.trans_le (mem_Ico.mp a).1),by omega⟩

theorem count (M J : ℕ) : (fail M J).card = M-TimedMean.mass J M := by
  let F := (Ico M (2*M)).filter (visits 32 J)
  have h : F.card = TimedMean.mass J M := by
    have g : ∑ x ∈ Ico M (2*M), TimedMean.bit J x = TimedMean.mass J M := by
      rw [sum_Ico_eq_sum_range,show 2*M-M=M by omega];rfl
    unfold TimedMean.bit at g
    rwa [←sum_filter,sum_const,smul_eq_mul,mul_one] at g
  have a : F.card + (fail M J).card = (Ico M (2*M)).card := card_filter_add_card_filter_not _
  rw [h,Nat.card_Ico] at a
  omega

theorem sandwich (p : 0<M) (v : limit M ≤ J) :
    (bad M).card ≤ M-TimedMean.mass J M ∧
      M-TimedMean.mass J M ≤ (bad M).card + (unresolved M).card := by
  rw [←count]
  constructor
  · apply card_le_card
    intro x a
    obtain ⟨h,q⟩ := mem_filter.mp a
    exact mem_filter.mpr ⟨h,fun z => q (sound safe z)⟩
  apply le_trans _ (card_union_le ..)
  apply card_le_card
  intro x a
  obtain ⟨h,q⟩ := mem_filter.mp a
  by_cases e : x ∈ unresolved M
  · exact mem_union_right _ e
  exact mem_union_left _ (mem_filter.mpr ⟨h,fun u => q ((hits h e p v).mp u)⟩)

theorem accurate (c : ℕ) :
    ∀ᶠ M in atTop, ∀ J ≥ limit M, c*(M-TimedMean.mass J M-(bad M).card) < M := by
  filter_upwards [small c,eventually_gt_atTop 0] with M h p
  intro J v
  have u := (sandwich p v).2
  exact (Nat.mul_le_mul_left c (by omega : M-TimedMean.mass J M-(bad M).card ≤ (unresolved M).card)).trans_lt h

theorem exactRate (F : ℕ → ℕ) (v : ∀ M, limit M ≤ F M) :
    Tendsto (fun M => ((M-TimedMean.mass (F M) M-(bad M).card:ℕ):ℝ)/M) atTop (𝓝 0) := by
  apply decay (F:=fun M => M-TimedMean.mass (F M) M-(bad M).card)
  intro c
  filter_upwards [accurate c] with M h
  exact h _ (v M)

theorem ifAll (a : ∀ x, 0<x → Converges x) (c : ℕ) :
    ∀ᶠ M in atTop, c*(M-TimedMean.mass (limit M) M) < M := by
  filter_upwards [accurate c,eventually_gt_atTop 0] with M h p
  have e : bad M = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x v
    obtain ⟨b,r⟩ := mem_filter.mp v
    exact r (a _ (p.trans_le (mem_Ico.mp b).1))
  simpa only [e,card_empty,Nat.sub_zero] using h _ le_rfl
#print axioms exactRate
end
end TimedExact
