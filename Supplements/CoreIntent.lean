import Proofs.JointEntryMass
import Proofs.FirstWeights
import Proofs.GuardFourCases
import Proofs.Bridge
import Mathlib.Tactic

namespace IntentAudit
open CrossScale Clock24 OddCharge WordCover FirstClock GuardSwitch GuardSparse

theorem entries_all (x d n Y : ℕ) (p : 0 < d) :
    Competition.exactCount Y (odds x n) (run x n) (d+n) =
    bill (fun i => bill (fun y => bit (y%2=1) *
      bit (Fresh x (run y d) (odds y d) (i+1))) Y) n := by
  by_cases q : 0 < odds x n
  · exact JointEntry.exactEntries x d n Y p q
  rw [← JointEntry.weightedEntries x d n Y (fun y => bit (y%2=1)) p
    (by intro y _ e; simp [bit,e])]
  have zero : odds x n = 0 := by omega
  have empty (y : ℕ) : bit (y%2=1) * bit (JointEntry.EndKey x y d n) = 0 := by
    by_cases o : y%2=1
    · have a : ∀ i : ℕ, 0 < odds y (i+1) := by
        intro i
        induction i with
        | zero => simp [odds,run,o]
        | succ i ih => rw [odds]; omega
      have ne : ¬JointEntry.EndKey x y d n := by
        intro h
        obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero (show d+n ≠ 0 by omega)
        have t := h.2
        rw [hi,zero] at t
        exact (a i).ne' t
      simp [bit,ne]
    simp [bit,o]
  simp only [Competition.exactCount,zero,if_true,if_neg (show d+n ≠ 0 by omega),empty, Competition.empty]

theorem zero_depth_fails : Competition.exactCount 0 (odds 1 0) (run 1 0) (0+0) ≠
    bill (fun i => bill (fun y => bit (y%2=1) *
      bit (Fresh 1 (run y 0) (odds y 0) (i+1))) 0) 0 := by
  simp [Competition.exactCount,odds,bill]

theorem first_failure {r : ℕ} (hr : r=7 ∨ r=19 ∨ r=23 ∨ r=31) :
    ∃ a n, a%36=r ∧ Candidates a ∧ a.log2<n ∧ n≤31 ∧
      (∀ i<n, Check a i) ∧ ¬Check a n := by
  classical
  obtain ⟨a,m,e,c,_,l,v⟩ := GuardFourCases.each hr
  have fail : ∃ n, ¬Check a n := ⟨m,v⟩
  let n := Nat.find fail
  have z : ¬Check a n := Nat.find_spec fail
  have cap : n ≤ m := Nat.find_min' fail v
  exact ⟨a,n,e,c,lt_of_not_ge fun b => z (GuardSparse.restrict c.2 b),cap.trans l,
    fun i hi => of_not_not (Nat.find_min fail hi),z⟩

theorem pointwise_hits :
    TriplePath.hits 3 ↔ GateTest.Converges 3 := CollatzResearch.ordinary_iff_shortcut _
theorem one_step_distinct : TriplePath.orbit 3 1 = 10 ∧ run 3 1 = 5 := by decide

open FirstBudget Finset
theorem first_share (z C : ℕ → ℕ) (n : ℕ) (pos : 0 < n)
    (distinct : ∀ i<n, ∀ j<n, z i=z j → i=j)
    (h : ∀ i<n, Persistent (z i) (C i)) :
    ∑ i ∈ range n, (1:ℚ)/(C i) < 1 := by
  obtain ⟨d,g⟩ := common z C n h
  have p : 0 < (2:ℚ)^d*2^d := by positivity
  have eq (f : ℕ → ℕ) (m : ℕ) : (bill f m : ℚ) = ∑ i ∈ range m, (f i : ℚ) := by
    induction m with
    | zero => simp [bill]
    | succ m ih => rw [bill,Nat.cast_add,ih,sum_range_succ]
  have up : (bill (fun i => Mass (z i) d d) n : ℚ) ≤ 2^d*2^d := by
    exact_mod_cast total z n d d distinct
  rw [eq] at up
  calc
    _ < ∑ i ∈ range n, (Mass (z i) d d : ℚ)/(2^d*2^d) := by
      apply sum_lt_sum_of_nonempty (nonempty_range_iff.mpr pos.ne')
      intro i hi
      have l := g d le_rfl i (mem_range.mp hi)
      have v : 0 < C i := Nat.pos_of_ne_zero fun b => by simp [b] at l
      rw [div_lt_div_iff₀ (by exact_mod_cast v : 0 < (C i:ℚ)) p,one_mul,mul_comm (↑(Mass _ _ _):ℚ)]
      exact_mod_cast l
    _ ≤ 1 := by rw [← Finset.sum_div];exact (div_le_one p).mpr up
#print axioms entries_all
#print axioms zero_depth_fails
#print axioms first_failure
#print axioms first_share
end IntentAudit
#print axioms IntentAudit.pointwise_hits
#print axioms IntentAudit.one_step_distinct
