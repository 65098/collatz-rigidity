import ResidueBridge
namespace ResidueDecode
open Finset Classical Clock24 CrossScale NearLanding ResidueBand
noncomputable section
variable {b z k n M s : ℕ}

/-- The count of odd steps bounds the additive term even if the positions
    of those steps are otherwise arbitrary. -/
theorem upper (h : 2*k ≤ odds z b) :
    2^b*run z b < 3^odds z b*(z+2*2^(b-k)) := by
  have v := Competition.oddsBound z b
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le' (show k ≤ b by omega)
  rw [Nat.add_sub_cancel,ChargeLanding.splitOdds,shifted,pow_add,pow_add]
  rw [ChargeLanding.splitOdds] at h
  have t := Competition.oddsBound (run z d) k
  have w : 2^k ≤ 3^odds z d :=
    (Nat.pow_le_pow_left (by decide : 2 ≤ 3) k).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have a := IslandPortRatioFutureDrop.affine z d
  have e := IslandPortRatioFutureDrop.affine (run z d) k
  have u : 0 < 3^odds z d*3^odds (run z d) k := by positivity
  linarith only [Nat.mul_le_mul_left (3^odds (run z d) k) a,
    Nat.mul_le_mul_left (2^d) e, Nat.mul_le_mul_left (2^d*3^odds (run z d) k) w,u,
    Nat.zero_le (2^d*3^odds (run z d) k)]

def interior (k b z : ℕ) := z+2*2^(b-k) ≤ 2^b

theorem decode (h : 2*k ≤ odds z b) (p : interior k b z) (l : 2^(b-1) ≤ z) :
    3^odds z b ≤ 2*run z b ∧ run z b < 3^odds z b := by
  constructor
  · have a : 2^b ≤ 2*z := by
      apply (Nat.pow_le_pow_right (by decide : 0<2) (show b ≤ b-1+1 by omega)).trans
      rw [pow_succ,mul_comm]
      exact Nat.mul_le_mul_left _ l
    apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos b)
    linarith only [Nat.mul_le_mul_left (3^odds z b) a,show 3^odds z b*z ≤ 2^b*run z b from OddCharge.ordered z b]
  apply Nat.lt_of_mul_lt_mul_left (a:=2^b)
  rw [mul_comm (2^b) (3^odds z b)]
  exact (upper h).trans_le (Nat.mul_le_mul_left _ p)

theorem unique {y t : ℕ} (l : 3^s ≤ 2*y) (h : y < 3^s)
    (a : 3^t ≤ 2*y) (u : y < 3^t) : s = t := by
  by_contra e
  rcases lt_or_gt_of_ne e with f|f
  · have c := Nat.pow_le_pow_right (by decide : 0<3) f
    rw [pow_succ] at c
    omega
  have c := Nat.pow_le_pow_right (by decide : 0<3) f
  rw [pow_succ] at c
  omega

theorem large (d : k*k+k ≤ n) (v : M ≤ k) (S : s ∈ band n k M) :
    2*k ≤ s := by
  have a := (mem_Icc.mp S).1
  rw [add_mul,one_mul] at a
  have u := Nat.mul_le_mul_right k v
  omega

theorem trim (Z : Finset ℕ) (u : ∀ z ∈ Z, z ≤ 2^b) :
    Z.card ≤ (Z.filter (interior k b)).card + 2*2^(b-k) := by
  let U := Ioc (2^b-2*2^(b-k)) (2^b)
  by_cases p : 2*2^(b-k) ≤ 2^b
  · have sub : Z ⊆ Z.filter (interior k b) ∪ U := by
      intro z h
      by_cases a : interior k b z
      · exact mem_union_left _ (mem_filter.mpr ⟨h,a⟩)
      have := u z h
      unfold interior at a
      exact mem_union_right _ (mem_Ioc.mpr ⟨by omega,by omega⟩)
    apply ((card_le_card sub).trans (card_union_le ..)).trans
    unfold U
    rw [Nat.card_Ioc]
    omega
  have e : Z ⊆ range (2^b+1) := fun _ h => mem_range.mpr (Nat.lt_succ_of_le (u _ h))
  have a := card_le_card e
  rw [card_range] at a
  omega
#print axioms decode
end
end ResidueDecode
