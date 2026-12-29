import TimedTight
namespace TimedMinimum
open Finset Classical CrossScale Filter Topology TimedClock TimedTight
noncomputable section
variable {M x t : ℕ}

def settled (x J : ℕ) := ∃ i ≤ J, ∀ j, run x i ≤ run x j
def unresolved (M : ℕ) := (Ico M (2*M)).filter fun x => ¬settled x (limit M)

theorem attain (x : ℕ) : ∃ i, ∀ j, run x i ≤ run x j := by
  obtain ⟨y,⟨t,e⟩,p⟩ := FloorUnion.least (P:=fun y => ∃ i, run x i = y) ⟨x,0,rfl⟩
  exact ⟨t,fun j => e.le.trans (p _ ⟨j,rfl⟩)⟩

theorem finite (B : ℕ) : ∃ K, ∀ y ≤ B, settled y K := by
  choose f hf using attain
  exact ⟨(range (B+1)).sup f,fun y u =>
    ⟨f y,le_sup (f:=f) (mem_range.mpr (by omega)),hf y⟩⟩

theorem shift {K : ℕ} (u : settled (run x t) K) : settled x (t+K) := by
  obtain ⟨i,l,f⟩ := u
  obtain ⟨j,p⟩ := attain x
  by_cases h : j<t
  · exact ⟨j,by omega,p⟩
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h)
  refine ⟨t+i,by omega,fun y => le_trans ?_ (p y)⟩
  rw [Clock24.shifted,Clock24.shifted]
  exact f a

theorem keep {K B : ℕ} (g : ∀ y ≤ B, settled y K)
    (a : K ≤ bits M/800) : unresolved M ⊆ miss M B := by
  intro x v
  obtain ⟨u,q⟩ := mem_filter.mp v
  refine mem_filter.mpr ⟨u,?_⟩
  intro t w
  apply lt_of_not_ge
  intro e
  obtain ⟨i,l,f⟩ := shift (g (run x t) e)
  exact q ⟨i,by unfold deadline limit at *;omega,f⟩

theorem small (c : ℕ) : ∀ᶠ M in atTop, c*(unresolved M).card < M := by
  obtain ⟨B,_,u⟩ := tight c
  obtain ⟨K,g⟩ := finite B
  filter_upwards [u,RapidLimit.large.eventually (eventually_ge_atTop (800*K))] with M h w
  exact (Nat.mul_le_mul_left _ (card_le_card (keep (M:=M) g (by omega)))).trans_lt (h B le_rfl)

theorem decay {F : ℕ → ℕ} (a : ∀ c : ℕ, ∀ᶠ M in atTop, c*F M < M) :
    Tendsto (fun M => (F M:ℝ)/M) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro x q
    exact Eventually.of_forall fun _ => q.trans_le (by positivity)
  intro ε q
  obtain ⟨c,f⟩ := exists_nat_gt (1/ε)
  have v : (0:ℝ)<c := lt_trans (by positivity) f
  filter_upwards [a c,eventually_gt_atTop 0] with M g h
  apply lt_trans _ ((one_div_lt q v).mp f)
  rw [div_lt_div_iff₀ (by positivity) v,one_mul,mul_comm]
  exact_mod_cast g

theorem exactMin : Tendsto (fun M => ((unresolved M).card:ℝ)/M) atTop (𝓝 0) :=
  decay (F:=fun M => (unresolved M).card) small

theorem allThresholds (a : x ∈ Ico M (2*M)) (e : x ∉ unresolved M) (b : ℕ) :
    (∃ i, run x i ≤ b) ↔ ∃ i ≤ limit M, run x i ≤ b := by
  have s : settled x (limit M) := by
    by_contra h
    exact e (mem_filter.mpr ⟨a,h⟩)
  obtain ⟨i,u,g⟩ := s
  exact ⟨fun ⟨j,w⟩ => ⟨i,u,(g j).trans w⟩,fun ⟨j,_,w⟩ => ⟨j,w⟩⟩
#print axioms exactMin
end
end TimedMinimum
