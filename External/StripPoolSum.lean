-- Lean 4.30.0-rc2. Charge all first-entry trajectories to one harmonic sum.
import StripPoolReturns
namespace StripPoolSum
open GuardDualFuture ForestGateFamily GuardDualTable StripPoolAfter StripPoolClock
open StripNearTest StripPreSpan StripPoolCharge FloorVisits CrossScale Clock24 Finset
open GuardLinkTopWindow ForestLateList StripFuzzySpan StripPoolSample
noncomputable section
variable {n x y z v t u r s p q l m a b : ℕ}
open StripPoolLoss StripPoolShield StripPoolPhase StripPoolLong Classical
def step (v : ℕ) : ℝ := 1/(3*(v:ℝ)+1)
def indices (x t : ℕ) := (range t).filter fun i => run x i%2=1
def path (x t : ℕ) := (indices x t).image (run x)
theorem pathCost (L : Landing (2^height n) x z t) :
    (path x t).card=odds x t ∧ toll x t=∑ v∈path x t,step v := by
  have g : Set.InjOn (run x) (indices x t) := by
    intro i h k w e
    rcases lt_trichotomy i k with l|l|l
    · exact (StripPoolReturns.once L l (mem_range.mp (mem_filter.mp w).1) e).elim
    · exact l
    exact (StripPoolReturns.once L l (mem_range.mp (mem_filter.mp h).1) e.symm).elim
  unfold path
  rw [card_image_of_injOn g,sum_image g]
  constructor
  · clear g L
    induction t with
    | zero => simp [odds,indices]
    | succ t ih =>
      unfold indices at *
      rw [odds,range_add_one,filter_insert]
      split
      next h =>
        rw [card_insert_of_notMem (by simp),ih,h]
      next h => rw [ih,show run x t%2=0 by omega,add_zero]
  unfold indices
  rw [sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases e : run x i%2=0
  · simp [e]
  simp [show run x i%2=1 by omega,step]

theorem disjoint (L : Landing (2^height n) x z t) (R : Landing (2^height n) y v u)
    (d : z≠v) : Disjoint (path x t) (path y u) := by
  apply disjoint_left.mpr
  intro w h g
  obtain ⟨i,i0,rfl⟩ := mem_image.mp h
  obtain ⟨r,r0,e⟩ := mem_image.mp g
  have l := (FloorVisits.label (r:=0) L (mem_range.mp (mem_filter.mp i0).1).le).1
  have m := (FloorVisits.label (r:=0) R (mem_range.mp (mem_filter.mp r0).1).le).1
  rw [e] at m
  rcases lt_trichotomy (t-i) (u-r) with h|h|h
  · exact (m.2.2 _ h).not_ge (l.1.trans_le l.2.1)
  · exact d (l.1.symm.trans ((congrArg (run (run x i)) h).trans m.1))
  exact (l.2.2 _ h).not_ge (m.1.trans_le m.2.1)

theorem initialSum (s : ℕ) : ∑ v∈range (2^s),step v ≤ (s:ℝ)+1 := by
  induction s with
  | zero => simp [step]
  | succ s ih =>
    have t : 2^s≤2^(s+1) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [←sum_range_add_sum_Ico _ t,Nat.cast_succ,add_right_comm (s:ℝ) 1 1]
    apply add_le_add ih
    apply le_trans (b:=∑ _v∈Ico (2^s) (2^(s+1):ℕ), (1:ℝ)/2^s)
    · apply sum_le_sum
      intro i m
      have e : (2:ℝ)^s≤ i := by exact_mod_cast (mem_Ico.mp m).1
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    rw [sum_const,nsmul_eq_mul,Nat.card_Ico,show (2:ℕ)^(s+1)-2^s=2^s by rw [pow_succ];omega,
      Nat.cast_pow,Nat.cast_ofNat,mul_one_div,div_self (by positivity)]

theorem cost {S : Finset ℕ} (w : S.card≤2^s) : ∑ v∈S,step v ≤ (s:ℝ)+2 := by
  have d : S ∩ range (2^s)⊆S := inter_subset_left
  have u : S \ (S ∩ range (2^s)) = S \ range (2^s) := by ext; simp
  rw [←sum_sdiff d,u,add_comm (∑ v∈S \ range (2^s),step v),show (s:ℝ)+2=s+1+1 by ring]
  apply add_le_add
  · exact (sum_le_sum_of_subset_of_nonneg inter_subset_right (fun i _ _ => by unfold step;positivity)).trans (initialSum s)
  apply le_trans (b:=∑ _v∈S \ range (2^s),(1:ℝ)/2^s)
  · apply sum_le_sum
    intro i m
    have e : (2:ℝ)^s≤ i := by exact_mod_cast (le_of_not_gt (mt mem_range.mpr (mem_sdiff.mp m).2))
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  rw [sum_const,nsmul_eq_mul,mul_one_div,div_le_one (by positivity)]
  exact_mod_cast (card_le_card (sdiff_subset (s:=S) (t:=range (2^s)))).trans w

theorem total {W : Finset ℕ} {X Z T : ℕ → ℕ}
    (L : ∀ i∈W,Landing (2^height n) (X i) (Z i) (T i))
    (G : Set.InjOn Z W) (H : (∑ i∈W,odds (X i) (T i))≤2^s) :
    (∑ i∈W,toll (X i) (T i)) ≤ (s:ℝ)+2 := by
  let P := fun i => path (X i) (T i)
  have d : Set.PairwiseDisjoint (W : Set ℕ) P := by
    intro i h j g ne
    exact disjoint (L _ h) (L _ g) (fun e => ne (G h g e))
  have h : (W.biUnion P).card≤2^s := by
    rw [card_biUnion d]
    exact (sum_congr rfl (fun i b => (pathCost (L i b)).1)).trans_le H
  have u := cost h
  rw [sum_biUnion d] at u
  exact (sum_congr rfl (fun i b => (pathCost (L i b)).2)).trans_le u
#print axioms pathCost
#print axioms total
end
end StripPoolSum
