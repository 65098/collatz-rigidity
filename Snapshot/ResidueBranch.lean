-- Lean 4.19 and 4.30.0-rc2. Only finite counts; no AP limit imported.
import BranchFrame
namespace ResidueBranch
open PeriodicApprox PrimitivePeriodic PrimitiveTail PrimitiveRoots SharedShell
open OddCharge WordCover Classical StableBasin FloorRoot FloorVisits CrossScale Clock24

-- The finite sieve already retains at least 1/600 of a complete period.
theorem proportion (k : Nat) : period k ≤ 600*numerator k := by
  let d := 216+600*(period k*period k)
  have z := Nat.le_trans (explicitBound d (show 216≤d by unfold d;omega))
    (Nat.mul_le_mul_left _ (contained k (2^d)))
  have a := Nat.mul_le_mul_left (period k) z
  rw [Nat.mul_left_comm] at a
  have b := Nat.le_trans a (Nat.mul_le_mul_left 600 (boundary k (2^d)).1)
  apply Nat.le_of_not_gt
  intro h
  have p := Nat.mul_le_mul_right (2^d) h
  rw [Nat.succ_mul,Nat.mul_comm (600*numerator k),Nat.mul_left_comm] at p
  rw [Nat.mul_add] at b
  have r : d<2^d := Nat.lt_two_pow_self
  unfold d at r b p
  omega

def Tag (H b x : Nat) := ∃ t, Landing H x b t
noncomputable def cell (k d r : Nat) (F : Nat → Prop) :=
  shell (fun x => F x ∧ x%period k=r) d

theorem sumCells (k d : Nat) (F : Nat → Prop) :
    bill (fun r => bit (ShortPass (9*k) r) * cell k d r F) (period k)
      = shell (fun x => F x ∧ ShortPass (9*k) x) d := by
  let f := fun r i => bit (ShortPass (9*k) r) *
      bit (F (2^d+i) ∧ (2^d+i)%period k=r)
  have a : bill (fun r => bit (ShortPass (9*k) r) * cell k d r F) (period k) =
      bill (fun r => bill (f r) (2^d)) (period k) := by
    apply Competition.sumEq
    intro r _
    unfold f cell shell tally
    rw [TripleAverage.scale]
  rw [a, TripleAverage.swap f]
  apply Competition.sumEq
  intro i _
  let v := (2^d+i)%period k
  have h : v<period k := Nat.mod_lt _ (Nat.pow_pos (by decide))
  have y (n : Nat) : bill (fun r => f r i) n =
      if v<n then bit (ShortPass (9*k) v)*bit (F (2^d+i)) else 0 := by
    induction n with
    | zero => simp [bill]
    | succ n ih =>
      rw [bill,ih]
      change _ + (bit (ShortPass (9*k) n)*bit (F (2^d+i) ∧ v=n)) = _
      rcases Nat.lt_trichotomy v n with p|p|p
      · simp [p,show v<n+1 by omega,show v≠n by omega,bit]
      · simp [p]
      · simp [show ¬v<n by omega,show ¬v<n+1 by omega,show v≠n by omega,bit]
  rw [y,if_pos h]
  have eq : ShortPass (9*k) v ↔ ShortPass (9*k) (2^d+i) :=
    periodic (by change v%period k=v;exact Nat.mod_eq_of_lt h)
  by_cases e : F (2^d+i) <;> simp [bit,eq,e]

theorem average (k d D S : Nat) (F : Nat → Prop)
    (ap : ∀ r<period k, ShortPass (9*k) r → S≤D*period k*cell k d r F) :
    S≤600*D*shell (fun x => F x ∧ ShortPass (9*k) x) d := by
  have l : numerator k*S ≤ D*period k*shell (fun x => F x ∧ ShortPass (9*k) x) d := by
    unfold numerator tally
    rw [Nat.mul_comm _ S,← sumCells,← TripleAverage.scale,← TripleAverage.scale]
    apply HubVariance.mono
    intro r h
    by_cases u : ShortPass (9*k) r
    · simpa [bit,u] using ap r h u
    · simp [bit,u]
  have p := Nat.le_trans (Nat.mul_le_mul_right S (proportion k))
    (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 600 l :
      600*numerator k*S≤600*(D*period k*shell (fun x => F x ∧ ShortPass (9*k) x) d))
  apply Nat.le_of_mul_le_mul_left _ (show 0<period k from Nat.pow_pos (by decide))
  exact Nat.le_trans p (Nat.le_of_eq (by ac_rfl))

theorem filteredShell (k d : Nat) (F : Nat → Prop) (size : 9*k≤d+1) :
    20^k*shell (fun x => F x ∧ ShortPass (9*k) x) d ≤
      20^k*shell (fun x => F x ∧ MinimalUnit x) d +
      22*(9*k+1)*(19^k*2^(d+1)) + 20^k*offset k := by
  have p := filtered (d+1) k F size
  rw [SharedShell.cut,SharedShell.cut _ d,Nat.mul_add,Nat.mul_add (20^k) (tally _ _)] at p
  have a : tally (fun x => F x ∧ MinimalUnit x) (2^d) ≤
      tally (fun x => F x ∧ ShortPass (9*k) x) (2^d) := by
    apply HubVariance.mono
    intro i _
    by_cases h : MinimalUnit i
    · simp [bit,h,pass (n:=9*k) h]
    · simp [bit,h]
  have g := Nat.mul_le_mul_left (20^k) a
  unfold offset;omega

def price (A b : Nat) := 600*(A*b)
def SieveCost (d k C : Nat) :=
  4*C*(22*(9*k+1)*(19^k*2^(d+1)) + 20^k*offset k) ≤ 20^k*2^d

-- A single error budget for an entire shell. E bounds a shortfall in all
-- accepted cells together. It need not bound each cell's relative error.
def Lower (H b k d A : Nat) :=
  3*2^d ≤ 4*price A b*shell (fun x => Tag H b x ∧ ShortPass (9*k) x) d

theorem fromAP {H b k d A : Nat}
    (ap : ∀ r<period k, ShortPass (9*k) r →
      3*2^d ≤ 4*(A*b)*period k*cell k d r (Tag H b)) : Lower H b k d A := by
  apply Nat.le_trans (average _ _ _ _ _ ap)
  unfold price
  exact Nat.le_of_eq (by ac_rfl)

theorem fromDeficit {H b k d A E : Nat}
    (p : 7*2^d ≤ 8*price A b*(shell (fun x => Tag H b x ∧ ShortPass (9*k) x) d + E))
    (cost : 8*price A b*E ≤ 2^d) : Lower H b k d A := by
  unfold Lower
  rw [Nat.mul_add, Nat.mul_assoc 8] at p
  rw [Nat.mul_assoc 4];omega

theorem base {H b k d A : Nat} (p : Lower H b k d A) (size : 9*k≤d+1)
    (cost : SieveCost d k (price A b)) :
    2^d≤2*price A b*shell (Base b) d := by
  have a : shell (fun x => Tag H b x ∧ MinimalUnit x) d ≤ shell (Base b) d := by
    apply HubVariance.mono
    intro i _
    by_cases u : Tag H b (2^d+i) ∧ MinimalUnit (2^d+i)
    · obtain ⟨t,q⟩ := u.1
      have h : Base b (2^d+i) := ⟨⟨t,q.1⟩,u.2⟩
      simp [bit,u,h]
    · simp only [bit,if_neg u,Nat.zero_le]
  let C := price A b
  have z := Nat.mul_le_mul_left (4*C) (filteredShell k d (Tag H b) size)
  rw [Nat.add_assoc,Nat.mul_add] at z
  have g := Nat.le_trans z (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ a)) cost)
  have q := Nat.mul_le_mul_left (20^k) p
  change 20^k*(3*2^d)≤20^k*(4*C*_) at q
  rw [Nat.mul_left_comm (4*C) (20^k),Nat.mul_left_comm (4*C) (20^k) (shell (Base b) d)] at g
  rw [← Nat.mul_assoc (20^k) (4*C), Nat.mul_assoc (20^k) (4*C)] at q
  apply Nat.le_of_mul_le_mul_left _ (show 0<20^k from Nat.pow_pos (by decide))
  change 20^k*2^d ≤ 20^k*(2*C*_)
  rw [Nat.mul_assoc 2, Nat.mul_left_comm _ 2]
  rw [Nat.mul_left_comm _ 3] at q
  rw [Nat.mul_assoc 4, Nat.mul_left_comm _ 4] at q
  rw [Nat.mul_assoc 4, Nat.mul_assoc 4, Nat.mul_left_comm (20^k) 4,
      Nat.mul_left_comm (20^k) 4 (C * shell (Base b) d)] at g
  omega

#print axioms proportion
#print axioms fromAP
#print axioms fromDeficit
#print axioms base
end ResidueBranch

