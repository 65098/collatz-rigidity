-- Lean 4.30.0-rc2. Distinct positions, not the number of visits, pay for the range.
import GuardLinkQuietSpread
import ForestRatioLimit
namespace GuardLinkFlowCost
open ForestGateFamily ForestPoolPairs GuardLinkJumpBox GuardLinkQuietDen GuardLinkQuietSpread
open ForestRatioActive Finset Classical StripTriStamp
noncomputable section
variable {n : ℕ} {P : Pair n} {i j : Arm n}
theorem formula (P : Pair n) (i j : Arm n) :
    modulus P i j = 3^(oddN P i - oddN P j) * 2^(timeN P j - timeN P i) := by
  apply Int.ofNat_inj.mp
  unfold modulus
  rw [Int.toNat_of_nonneg (positive P i j).le]
  unfold den;push_cast;rfl
theorem triangle (P : Pair n) (i j z : Arm n) :
    modulus P i z ≤ modulus P i j * modulus P j z := by
  rw [formula,formula,formula,mul_mul_mul_comm,←pow_add,←pow_add]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega))
    (Nat.pow_le_pow_right (by decide) (by omega))
def below (P : Pair n) (i : Arm n) (t : ℕ) := univ.filter fun z => modulus P i z<t
theorem charge (h : flow P i j) :
    ∀ t≤modulus P i j, t≤radix n ^ (below P i t).card := by
  induction h with
  | refl =>
    intro t l
    simp [formula] at l
    exact l.trans (Nat.one_le_pow _ _ (Nat.two_pow_pos _))
  | @tail u v _ e ih =>
    intro t l
    by_cases b : t≤modulus P i u
    · exact ih t b
    have r : modulus P u v≤radix n := by
      unfold modulus
      exact Int.toNat_le.mpr e
    have a := triangle P i u v
    have sub : below P i (modulus P i u) ⊂ below P i t := by
      refine ⟨fun z Z => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp Z).2.trans (by omega)⟩,?_⟩
      intro m
      exact (lt_irrefl _) (mem_filter.mp (m (show u∈below P i t from mem_filter.mpr
        ⟨mem_univ _,by omega⟩))).2
    apply le_trans (l.trans (a.trans (Nat.mul_le_mul (ih _ le_rfl) r)))
    rw [←pow_succ]
    exact Nat.pow_le_pow_right (Nat.two_pow_pos _) (card_lt_card sub)
def bits (n : ℕ) := (StripGateClock.gap ((n+2)^6)+2)*(2*(n+1))
theorem bound (h : flow P i j) : modulus P i j≤2^bits n := by
  unfold bits
  rw [pow_mul]
  apply (charge h _ le_rfl).trans
  apply Nat.pow_le_pow_right (Nat.two_pow_pos _)
  simpa [Arm,IslandPortRatioRelay.Col,mul_comm] using
    (card_le_univ (below P i (modulus P i j)))
theorem short (h : flow P i j) : timeN P j≤timeN P i+bits n ∧ oddN P i≤oddN P j+bits n := by
  have c := bound h
  rw [formula] at c
  have a : 2^(timeN P j-timeN P i)≤2^bits n :=
    (Nat.le_mul_of_pos_left _ (by positivity)).trans c
  have b : 2^(oddN P i-oddN P j)≤2^bits n :=
    (Nat.pow_le_pow_left (by decide : 2≤3) _).trans ((Nat.le_mul_of_pos_right _ (by positivity)).trans c)
  have := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp a
  have := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp b
  omega
#print axioms short
end
end GuardLinkFlowCost
