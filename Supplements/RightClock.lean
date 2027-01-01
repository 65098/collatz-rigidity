import StripLowChain
namespace RightClock
open Clock24 CrossScale StripLowChain GuardSourceTower
theorem power (z m : ℕ) : 2^m * run z m ≤ 4^odds z m * z := by
  induction m with
  | zero => simp [run,odds]
  | succ m ih =>
    rw [run,odds,pow_succ 2 m,pow_add]
    rw [mul_assoc]
    have step (x : ℕ) : 2*T x ≤ x*4^(x%2) := by
      unfold T
      split
      next l => rw [l,pow_zero];omega
      next l => rw [show x%2=1 by omega,pow_one];omega
    rw [mul_right_comm (4^odds z m)]
    exact (Nat.mul_le_mul_left _ (step _)).trans (by rw [←mul_assoc];exact Nat.mul_le_mul_right _ ih)

theorem cutoff {z m j A : ℕ} (p : 0<z) (q : z<2^(j+1)) (a : odds z m=A) :
    m < 2*A+j+1 := by
  have w := (Nat.le_mul_of_pos_right (2^m) (GateTest.pos z m p)).trans (power z m)
  rw [a] at w
  apply (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
  rw [Nat.add_assoc,pow_add,pow_mul]
  exact w.trans_lt (Nat.mul_lt_mul_of_pos_left q (by positivity))

open Finset
theorem separate (S : Finset ℕ) {d : ℕ} (p : 0<d) :
    ∃ F⊆S, S.card ≤ d*F.card ∧ ∀ i∈F, ∀ j∈F, i<j → i+d≤j := by
  let f := fun r => S.filter (fun j => j%d=r)
  obtain ⟨r,_,h⟩ := exists_max_image (range d) (fun r => (f r).card) (nonempty_range_iff.mpr p.ne')
  refine ⟨f r,filter_subset _ _,?_,?_⟩
  · have e : S ⊆ (range d).biUnion f := fun i hi => mem_biUnion.mpr
      ⟨_,mem_range.mpr (Nat.mod_lt i p),mem_filter.mpr ⟨hi,rfl⟩⟩
    apply ((card_le_card e).trans card_biUnion_le).trans
    simpa using (sum_le_sum (s:=range d) (g:=fun _ => (f r).card) h)
  intro i a j b u
  have e := (mem_filter.mp a).2.trans (mem_filter.mp b).2.symm
  have l := Nat.le_of_dvd (by omega : 0<j-i) ((Nat.modEq_iff_dvd' u.le).mp e)
  omega
#print axioms power
#print axioms cutoff
#print axioms separate
end RightClock
