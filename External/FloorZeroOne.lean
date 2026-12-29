import FloorGap
import BoundaryDensity

/-! A natural-number zero-one criterion using both colors on one shell. -/
namespace FloorZeroOne
open Finset FloorClock FloorForce GateTest Q3ShellCount Filter PrimitiveRoots

def m (h : ℕ) := (misses h (limit h)).card

theorem size (h : ℕ) : (box h).card = 2^h := by
  rw [box,Nat.card_Ico,pow_succ]
  omega

theorem bound (h : ℕ) : m h ≤ 2^h :=
  (card_le_card (show misses h (limit h) ⊆ box h from filter_subset ..)).trans (size h).le

theorem tally_card (P : ℕ → Prop) [DecidablePred P] (h : ℕ) :
    tally (fun i => P (2^h+i)) (2^h) = ((box h).filter P).card := by
  have eq (v : ℕ → ℕ) (n : ℕ) : OddCharge.bill v n = ∑ i ∈ range n, v i := by
    induction n with
    | zero => rfl
    | succ n ih => rw [OddCharge.bill,ih,sum_range_succ]
  rw [show ((box h).filter P).card = ∑ _i ∈ (box h).filter P, 1 by simp,
    sum_filter,box,sum_Ico_eq_sum_range,tally,eq,show 2^(h+1)-2^h=2^h by rw [pow_succ]; omega]
  apply sum_congr rfl
  intro i _
  by_cases p : P (2^h+i) <;> simp [WordCover.bit,p]

theorem both (a : ∃ x, 0<x ∧ ¬Converges x) :
    ∃ c K : ℕ, ∀ h ≥ K, 2^h ≤ c*m h ∧ 2^h ≤ 2*c*(2^h - m h) := by
  classical
  obtain ⟨c,L,q⟩ := BoundaryDensity.both a
  obtain ⟨J,v⟩ := eventually_atTop.mp (FloorGap.uniform (2*c))
  refine ⟨c,J+L,?_⟩
  intro h hh
  obtain ⟨g,b⟩ := q (2^h) (le_trans (by omega : L≤h) Nat.lt_two_pow_self.le)
  rw [tally_card Converges h] at g
  rw [tally_card (fun i => ¬Converges i) h] at b
  change 2^h ≤ c*(bad h).card at b
  have e : ((box h).filter Converges).card + (bad h).card = 2^h :=
    (card_filter_add_card_filter_not Converges).trans (size h)
  obtain ⟨r,t⟩ := v h (by omega) _ le_rfl
  change (bad h).card ≤ m h at r
  change 2*c*(m h-(bad h).card) < 2^h at t
  refine ⟨b.trans (Nat.mul_le_mul_left c r),?_⟩
  have y : ((box h).filter Converges).card =
      (m h-(bad h).card)+(2^h-m h) := by have := bound h; omega
  rw [y,Nat.mul_add] at g
  rw [Nat.mul_assoc] at t ⊢
  omega

theorem obstruction (a : ∃ x, 0<x ∧ ¬Converges x) :
    ∃ C K : ℕ, ∀ h ≥ K, (2^h)^2 ≤ C*m h*(2^h-m h) := by
  obtain ⟨c,K,u⟩ := both a
  refine ⟨c*(2*c),K,?_⟩
  intro h hh
  rw [sq]
  exact (Nat.mul_le_mul (u h hh).1 (u h hh).2).trans (le_of_eq (by ring))

theorem criterion :
    (∀ C K : ℕ, ∃ h ≥ K, C*m h*(2^h-m h)<(2^h)^2) ↔ ∀ x, 0<x → Converges x := by
  constructor
  · intro s x p
    by_contra n
    obtain ⟨C,K,v⟩ := obstruction ⟨x,p,n⟩
    obtain ⟨h,hh,q⟩ := s C K
    exact q.not_ge (v h hh)
  intro g C K
  obtain ⟨h,hh,q⟩ := (FloorClock.equivalence (d:=limit)
    (Eventually.of_forall fun _ => le_rfl)).mpr g C K
  refine ⟨h,hh,?_⟩
  rw [sq]
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.sub_le ..))
    (Nat.mul_lt_mul_of_pos_right q (Nat.two_pow_pos h))

#print axioms both
#print axioms criterion
end FloorZeroOne
