-- Lean 4.30.0-rc2. Two residue weights for late fibres of the shortcut map.
import StripLiftCount
namespace StripInverse
open Classical CrossScale Clock24
noncomputable section

def potential (z : ℕ) := if z%3=2 then 8 else 5

theorem pull (x z : ℕ) (e : T x=z) :
    x=2*z ∨ z%3=2 ∧ x=(2*z-1)/3 := by
  unfold T at e;split at e <;> omega

theorem count {A : Finset ℕ} {f : ℕ → ℕ} {P : ℕ}
    (s : ∀ y, (A.filter fun a => f a=y).card≤P) (j y : ℕ) :
    (A.filter fun t => run (f t) j=y).card*8^j ≤ P*potential y*13^j := by
  induction j generalizing y with
  | zero =>
    simp only [run,pow_zero,mul_one]
    exact (s y).trans (Nat.le_mul_of_pos_right P (by unfold potential;split <;> decide))
  | succ j ih =>
    let F (z : ℕ) := A.filter fun t => run (f t) j=z
    let B := A.filter fun t => run (f t) (j+1)=y
    by_cases e : y%3=2
    · have u : B ⊆ F (2*y) ∪ F ((2*y-1)/3) := by
        intro t h
        obtain ⟨a,b⟩ := Finset.mem_filter.mp h
        rcases pull _ _ b with g|g
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨a,g⟩)
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨a,g.2⟩)
      have m := (Finset.card_le_card u).trans (Finset.card_union_le _ _)
      have l : potential (2*y)=5 := by unfold potential;split <;> omega
      have k : potential ((2*y-1)/3)≤8 := by unfold potential;split <;> omega
      rw [pow_succ,← mul_assoc]
      apply (Nat.mul_le_mul_right 8 (Nat.mul_le_mul_right _ m)).trans
      rw [add_mul]
      apply (Nat.mul_le_mul_right 8 (Nat.add_le_add (ih _) (ih _))).trans
      rw [l,show potential y=8 by simp [potential,e],pow_succ]
      exact (Nat.mul_le_mul_right 8 (Nat.add_le_add_left
        (Nat.mul_le_mul_right (13^j) (Nat.mul_le_mul_left P k)) _)).trans_eq (by ring)
    have u : B ⊆ F (2*y) := by
      intro t h
      obtain ⟨a,b⟩ := Finset.mem_filter.mp h
      exact Finset.mem_filter.mpr ⟨a,(pull _ _ b).resolve_right (fun h => e h.1)⟩
    rw [pow_succ,← mul_assoc]
    apply (Nat.mul_le_mul_right 8 ((Nat.mul_le_mul_right _ (Finset.card_le_card u)).trans
      (ih _))).trans
    have k : potential (2*y)≤8 := by unfold potential;split <;> omega
    apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right (13^j)
      (Nat.mul_le_mul_left P k))).trans
    rw [show potential y=5 by simp [potential,e],pow_succ]
    nlinarith [Nat.zero_le (P*13^j)]

theorem power (j : ℕ) : 13^j≤8^j*2^((17*j+23)/24) := by
  apply (Nat.pow_le_pow_iff_left (by decide : (24:ℕ)≠0)).mp
  rw [mul_pow,← pow_mul,mul_comm j,pow_mul,← pow_mul (8:ℕ),mul_comm j,pow_mul,
    ← pow_mul (2:ℕ)]
  apply (Nat.pow_le_pow_left (by decide : 13^24≤8^24*2^17) j).trans
  rw [mul_pow,← pow_mul (2:ℕ)]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0<2) (by omega))

theorem capacity {A : Finset ℕ} {f : ℕ → ℕ} {P : ℕ}
    (s : ∀ y, (A.filter fun a => f a=y).card≤P) (j : ℕ) (Y : Finset ℕ) :
    (A.filter fun t => run (f t) j∈Y).card≤Y.card*(P*8*2^((17*j+23)/24)) := by
  have u : (A.filter fun t => run (f t) j∈Y) ⊆
      Y.biUnion (fun y => A.filter fun t => run (f t) j=y) := by
    intro t h
    obtain ⟨a,b⟩ := Finset.mem_filter.mp h
    exact Finset.mem_biUnion.mpr ⟨_,b,Finset.mem_filter.mpr ⟨a,rfl⟩⟩
  apply ((Finset.card_le_card u).trans Finset.card_biUnion_le).trans
  rw [← smul_eq_mul,← Finset.sum_const]
  apply Finset.sum_le_sum
  intro y _
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0<8^j)
  apply (count s j y).trans
  have k : potential y≤8 := by unfold potential;split <;> omega
  exact (Nat.mul_le_mul (Nat.mul_le_mul_left P k) (power j)).trans_eq (by ring)

#print axioms count
#print axioms capacity
end
end StripInverse
