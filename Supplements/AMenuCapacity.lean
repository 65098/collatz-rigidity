import ActiveJoin
namespace AuditCapacity
open GuardRunStack GuardRunBoundary GuardArmFilter IslandPower PrimitiveRoots

def M (h : ℕ) := 2^(h+2)+1
def Z (_ j : ℕ) := j

theorem exceeds (h : ℕ) : 2^(h/4) < M h := by
  unfold M
  have a := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : h/4 ≤ h+2)
  omega

theorem noneLeft (P : ℕ → ℕ → Prop) {h t : ℕ} (lt : t < 2*2^h) :
    ¬Full P M Z h t := by
  intro u
  have free : GuardRunIsland.free M Z h (2*t) := u.1.1.1.1.1.1.2
  have j : 2*t+1 < M h := by
    unfold M
    rw [pow_add]
    omega
  exact free (2*t+1) j 0 (Nat.zero_le _) 0 (Path.stop _)

theorem rateZero (P : ℕ → ℕ → Prop) (h : ℕ) : rate (Full P M Z) h = 0 := by
  have e (n : ℕ) (l : n ≤ 2*2^h) : tally (Full P M Z h) n = 0 := by
    unfold tally
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [OddCharge.bill,ih (by omega)]
      simp [WordCover.bit,noneLeft P (by omega : n < 2*2^h)]
  simp [rate,e _ le_rfl]

theorem controlWithoutRoomFalse :
    ¬ (∀ (a b : ℕ), 4*b<a → ∀ (m : ℕ → ℕ) (z : ℕ → ℕ → ℕ),
      ¬Summable (rate (Full (IslandNineBand.Q (threshold a b)) m z))) := by
  intro all
  apply all 5 1 (by decide) M Z
  rw [show rate (Full (IslandNineBand.Q (threshold 5 1)) M Z) = fun _ => 0 from funext (rateZero _)]
  exact summable_zero

#print axioms exceeds
#print axioms noneLeft
#print axioms rateZero
#print axioms controlWithoutRoomFalse
end AuditCapacity
