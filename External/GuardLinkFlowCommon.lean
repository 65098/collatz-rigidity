-- Lean 4.30.0-rc2. One common multiple for all denominators at the price of a spanning tree.
import GuardLinkFlowBox
namespace GuardLinkFlowCommon
open ForestGateFamily ForestPoolPairs GuardLinkJumpBox GuardLinkQuietSpread
open ForestRatioActive Finset Classical StripTriStamp GuardLinkFlowCost
noncomputable section
variable {n : ℕ} {P : Pair n} {i j : Arm n}
theorem via (P : Pair n) (i j z : Arm n) :
    modulus P i z ∣ modulus P i j * modulus P j z := by
  rw [formula,formula,formula,mul_mul_mul_comm,←pow_add,←pow_add]
  exact mul_dvd_mul (pow_dvd_pow _ (by omega)) (pow_dvd_pow _ (by omega))
def affordable (P : Pair n) (i : Arm n) (S : Finset (Arm n)) :=
  i∈S ∧ ∃ D : ℕ,0<D ∧ radix n * D ≤ radix n^S.card ∧ ∀ j∈S,modulus P i j ∣ D
theorem grow {S : Finset (Arm n)} (e : affordable P i S) {v : Arm n}
    (u : j∈S) (q : v∉S) (h : GuardLinkQuietDen.den P j v ≤ radix n) :
    affordable P i (insert v S) := by
  obtain ⟨I,D,d,g,k⟩ := e
  have b : 0<modulus P j v := by rw [formula];positivity
  refine ⟨mem_insert_of_mem I,D*modulus P j v,Nat.mul_pos d b,?_,?_⟩
  · rw [card_insert_of_notMem q,pow_succ,←mul_assoc]
    exact Nat.mul_le_mul g (Int.toNat_le.mpr h)
  intro x X
  rcases mem_insert.mp X with rfl|m
  · exact dvd_trans (via P i j _) (mul_dvd_mul (k j u) (dvd_refl _))
  exact dvd_mul_of_dvd_left (k x m) _
theorem common (P : Pair n) (i : Arm n) :
    ∃ D : ℕ,0<D ∧ radix n * D ≤ 2^bits n ∧ ∀ j,flow P i j → modulus P i j ∣ D := by
  let F := univ.filter (affordable P i)
  have t : affordable P i {i} := by
    refine ⟨by simp,1,by decide,by simp,?_⟩
    simp [formula]
  obtain ⟨S,s,m⟩ := exists_max_image F card ⟨{i},mem_filter.mpr ⟨mem_univ _,t⟩⟩
  have e := (mem_filter.mp s).2
  obtain ⟨D,d,l,k⟩ := e.2
  refine ⟨D,d,l.trans ?_,?_⟩
  · unfold bits
    rw [pow_mul]
    apply Nat.pow_le_pow_right (Nat.two_pow_pos _)
    simpa [Arm,IslandPortRatioRelay.Col,mul_comm] using card_le_univ S
  intro j h
  apply k
  induction h with
  | refl => exact e.1
  | @tail j v _ h ih =>
    by_contra u
    have q := m (insert v S) (mem_filter.mpr ⟨mem_univ _,grow e ih u h⟩)
    rw [card_insert_of_notMem u] at q
    omega
#print axioms common
end
end GuardLinkFlowCommon
