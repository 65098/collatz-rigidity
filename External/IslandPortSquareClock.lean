-- Lean 4.30.0-rc2. A square-root-scale deadline without any gap or score hypothesis.
import IslandPortVisitLane
import IslandPortIterPool
namespace IslandPortSquareClock
open IslandPortVisitBill IslandPortVisitCut IslandPortEarliestFee GuardSourceTower
open IslandPortThin IslandPortLateFee IslandPortLocalMass Classical GateTest
noncomputable section

def Fits (T W : ℕ → ℕ) := ∀ h, T h ≤ h+W (index h)
theorem earlyPaid {T W : ℕ → ℕ} (a : Fits T W)
    (p : Summable fun m => (W m:ℝ)/2^m) :
    Summable (mass (early T)) := by
  have q := IslandPortVisitCut.paid (early T) (fun _ _ => 0) (fun _ => 1) W
    (fun j => Finset.sdiff_subset.trans Finset.sdiff_subset) (by simpa using p)
  apply Summable.of_nonneg_of_le (fun _ => by unfold mass;positivity) _ q
  intro j
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro y v
  refine Finset.mem_filter.mpr ⟨v,by simp,?_⟩
  obtain ⟨b,e⟩ := Finset.mem_sdiff.mp v
  have no (i) (l : i≤j) (u : y%2^(i+1)∈base i) : j<T i := by
    by_contra! g
    exact e (Finset.mem_filter.mpr ⟨b,i,l,g,u⟩)
  have u : j<T j := no j le_rfl (by
    rw [Nat.mod_eq_of_lt (Finset.mem_range.mp (GuardBloomCost.fitsPool j (Finset.mem_sdiff.mp b).1))]
    exact b)
  let m := index j
  have z : 0<W m := by have := a j;unfold m;omega
  let V := visits (cell (early T) (fun _ _ => 0) m 0) j y
  have sub : V ⊆ Finset.Ico (j+1-W m) j := by
    intro i r
    obtain ⟨o,f⟩ := Finset.mem_filter.mp r
    have l := Finset.mem_range.mp o
    obtain ⟨d,g,_⟩ := Finset.mem_filter.mp f
    have t := no i l.le (Finset.mem_sdiff.mp d).1
    have h := a i
    rw [atBlock g] at h
    exact Finset.mem_Ico.mpr ⟨by omega,l⟩
  have t := Finset.card_le_card sub
  rw [Nat.card_Ico] at t
  change V.card < W m
  omega

theorem sufficient {T W : ℕ → ℕ} (a : Fits T W)
    (p : Summable fun m => (W m:ℝ)/2^m)
    (s : Summable (mass (long T base))) : CollatzGoal.FinalBound := by
  apply CollatzGoal.criterion.mp
  intro x l
  by_contra g
  apply IslandPortThin.seed ⟨x,l,g⟩
  apply Summable.of_nonneg_of_le (fun _ => by unfold mass; positivity) _
    ((earlyPaid a p).add s)
  intro j
  have sub : base j ⊆ early T j ∪ long T base j := by
    intro y v
    simp [early,v]
  simp only [mass,← add_div,← Nat.cast_add]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr
    ((Finset.card_le_card sub).trans (Finset.card_union_le _ _))) (by positivity)

def span (A : ℕ → ℕ) (m : ℕ) := 2^m / A m
def clock (A : ℕ → ℕ) (h : ℕ) :=
  (Finset.range (h+1)).sup fun t => t+span A (index t)
def guard (A : ℕ → ℕ) (m : ℕ) := span A m + span A (m-1)

theorem mono (A : ℕ → ℕ) : Monotone (clock A) :=
  fun _ _ l => Finset.sup_mono (Finset.range_mono (Nat.succ_le_succ l))

theorem below (A : ℕ → ℕ) : Fits (clock A) (guard A) := by
  intro h
  apply Finset.sup_le
  intro t b
  have l : t≤h := Nat.le_of_lt_succ (Finset.mem_range.mp b)
  unfold guard
  by_cases z : t=0
  · subst t
    have g : span A (index 0)≤1 := by simpa [index] using Nat.div_le_self 1 (A 0)
    by_cases e : h=0
    · subst h;omega
    omega
  have hp : h≠0 := by omega
  have d : index t ≤ index h := Nat.div_le_div_right
    ((Nat.le_log2 hp).mpr ((Nat.log2_self_le z).trans l))
  by_cases f : index t=index h ∨ index t=index h-1
  · rcases f with e|e <;> rw [e] <;> omega
  have q : span A (index t)≤t := (Nat.div_le_self _ _).trans
    ((Nat.pow_le_pow_right (by decide) (Nat.div_le_self _ _)).trans (Nat.log2_self_le z))
  have r : t*2≤h := by
    have a : t.log2+1+1≤h.log2 := by unfold index at *;omega
    have b := (Nat.pow_le_pow_right (by decide : 0<2) a).trans (Nat.log2_self_le hp)
    rw [pow_succ] at b
    exact (Nat.mul_le_mul_right _ (Nat.lt_log2_self (n:=t)).le).trans b
  omega

theorem price {A : ℕ → ℕ} (v : IslandPortIterLog.Valid A) :
    Summable fun m => (guard A m:ℝ)/2^m := by
  have s : Summable fun m => (span A m:ℝ)/2^m := by
    apply Summable.of_nonneg_of_le (fun _ => by positivity) _ v.2
    intro m
    rw [div_le_div_iff₀ (by positivity) (by exact_mod_cast v.1 m : (0:ℝ)<A m),one_mul]
    exact_mod_cast Nat.div_mul_le_self (2^m) (A m)
  have t : Summable fun m : ℕ => (span A (m-1):ℝ)/2^m := by
    apply (summable_nat_add_iff 1).mp
    apply (s.div_const 2).congr
    intro m
    simp [pow_succ]; ring
  simpa [guard,add_div] using s.add t

theorem ranked (K : ℕ → ℕ → ℕ → ℕ) {A : ℕ → ℕ} (v : IslandPortIterLog.Valid A)
    {R : ℝ} (r : 0≤R) (l : IslandPortVisitLane.late K (clock A) R) :
    CollatzGoal.FinalBound :=
  sufficient (below A) (price v) (IslandPortVisitLane.control K _ (mono A) r l)
#print axioms earlyPaid
#print axioms ranked
end
end IslandPortSquareClock
