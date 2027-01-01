import StripFanJoint
namespace RightFan
open StripInverse StripPostClock CrossScale Clock24 Classical
-- Refine StripInverse.count by using the minimum terminal weight 5 at depth zero.
theorem refined {A : Finset ℕ} {f : ℕ → ℕ} {P : ℕ}
    (s : ∀ y, (A.filter fun a => f a=y).card≤P) (j y : ℕ) :
    (A.filter fun t => run (f t) j=y).card*5*8^j ≤ P*potential y*13^j := by
  induction j generalizing y with
  | zero =>
    simp only [run,pow_zero,mul_one]
    exact Nat.mul_le_mul (s y) (by unfold potential;split <;> decide)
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
      apply (Nat.mul_le_mul_right 8 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right 5 m))).trans
      rw [add_mul,add_mul]
      apply (Nat.mul_le_mul_right 8 (Nat.add_le_add (ih _) (ih _))).trans
      rw [l,show potential y=8 by simp [potential,e],pow_succ]
      exact (Nat.mul_le_mul_right 8 (Nat.add_le_add_left
        (Nat.mul_le_mul_right (13^j) (Nat.mul_le_mul_left P k)) _)).trans_eq (by ring)
    have u : B ⊆ F (2*y) := by
      intro t h
      obtain ⟨a,b⟩ := Finset.mem_filter.mp h
      exact Finset.mem_filter.mpr ⟨a,(pull _ _ b).resolve_right (fun h => e h.1)⟩
    rw [pow_succ,← mul_assoc]
    apply (Nat.mul_le_mul_right 8 ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_right 5 (Finset.card_le_card u))).trans
      (ih _))).trans
    have k : potential (2*y)≤8 := by unfold potential;split <;> omega
    apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right (13^j)
      (Nat.mul_le_mul_left P k))).trans
    rw [show potential y=5 by simp [potential,e],pow_succ]
    nlinarith [Nat.zero_le (P*13^j)]

theorem spread {U : Finset ℕ} {W d a : ℕ} (l : radius W≤U.card)
    (p : ∀ x∈U, run x d=a) : 120*StripPostClock.unit W≤17*d+17 := by
  have h (y : ℕ) : (U.filter fun x => id x=y).card≤1 := by
    apply Finset.card_le_one.mpr
    intro x b z c
    exact (Finset.mem_filter.mp b).2.trans (Finset.mem_filter.mp c).2.symm
  have z := refined h d a
  rw [Finset.filter_true_of_mem (by intro x t;exact p x t),one_mul] at z
  have r : 2^(5*StripPostClock.unit W)*5*8^d ≤ 8*13^d :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right 5 l)).trans (z.trans
      (Nat.mul_le_mul_right _ (by unfold potential;split <;> decide)))
  have e := Nat.pow_le_pow_left r 24
  rw [mul_pow,mul_pow,mul_pow,←pow_mul,←pow_mul,←pow_mul,mul_comm d 24,pow_mul 8 24 d,pow_mul 13 24 d] at e
  have b := e.trans (Nat.mul_le_mul (by decide : 8^24≤5^24*2^17)
    (Nat.pow_le_pow_left (by decide : 13^24≤8^24*2^17) d))
  rw [mul_pow,←pow_mul 2 17 d] at b
  have g : 2^(5*StripPostClock.unit W*24) ≤ 2^(17*d+17) := by
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0<5^24*(8^24)^d)
    rw [pow_add]
    rw [←mul_assoc]
    apply b.trans_eq
    ac_rfl
  have := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp g
  omega
#print axioms refined
#print axioms spread
end RightFan
