import Q1SyncTail

/-! A low-bit counting inequality on a fixed, arbitrary finite row set.
It is useful after the number of gaps in the odd order has been controlled. -/
noncomputable section
namespace Q1Sync
open RankAudit Finset

def shift (T P : Finset ℕ) (m i : ℕ) :=
  T.filter fun x => (x+2*i)%(2*m) ∈ P

theorem shift_step (T P : Finset ℕ) (m i : ℕ) :
    (shift T P m (i+1)).card ≤ (shift T P m i).card + (breaks T).card := by
  let A := (shift T P m (i+1)).filter fun x => x+2 ∈ T
  have sub : shift T P m (i+1) ⊆ A ∪ breaks T := by
    intro x hx
    by_cases h : x+2 ∈ T
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨(mem_filter.mp hx).1,h⟩)
  have k : A.card ≤ (shift T P m i).card := by
    apply card_le_card_of_injOn (fun x => x+2)
    · intro x hx
      have a := mem_filter.mp (show x ∈ A from hx)
      have b := (mem_filter.mp a.1).2
      refine mem_filter.mpr ⟨a.2,?_⟩
      rwa [show x+2+2*i=x+2*(i+1) by omega]
    · exact fun _ _ _ _ e => Nat.add_right_cancel e
  exact ((card_le_card sub).trans (card_union_le _ _)).trans (Nat.add_le_add_right k _)

theorem shift_iter (T P : Finset ℕ) (m i l : ℕ) :
    (shift T P m (i+l)).card ≤ (shift T P m i).card + l*(breaks T).card := by
  induction l with
  | zero => simp
  | succ l ih =>
    have v := shift_step T P m (i+l)
    rw [Nat.succ_mul,← Nat.add_assoc i l 1]
    omega

theorem shift_sum (T P : Finset ℕ) (m : ℕ) :
    ∑ i ∈ range m, (shift T P m i).card ≤ T.card * P.card := by
  simp only [shift,card_filter]
  rw [sum_comm]
  refine le_trans (sum_le_sum (g:=fun _ => P.card) ?_) ?_
  · intro x _
    rw [← card_filter]
    apply card_le_card_of_injOn (fun i : ℕ => (x+2*i)%(2*m))
    · exact fun _ hi => (mem_filter.mp hi).2
    intro i hi j hj e
    have a := mem_range.mp (mem_filter.mp hi).1
    have b := mem_range.mp (mem_filter.mp hj).1
    have mo : 2*i ≡ 2*j [MOD 2*m] := Nat.ModEq.add_left_cancel' x e
    have eq := mo.eq_of_lt_of_lt (by omega) (by omega)
    omega
  · rw [sum_const,smul_eq_mul]

theorem shift_bound (T P : Finset ℕ) (m : ℕ) :
    m*(T.filter fun x => x%(2*m) ∈ P).card ≤
      T.card * P.card + m * (m*(breaks T).card) := by
  have cyc : (T.filter fun x => x%(2*m) ∈ P) = shift T P m m := by
    simp [shift]
  rw [cyc]
  have v : ∑ _i ∈ range m, (shift T P m m).card ≤
      ∑ i ∈ range m, ((shift T P m i).card + m*(breaks T).card) := by
    apply sum_le_sum
    intro i hi
    have a := mem_range.mp hi
    have b := shift_iter T P m i (m-i)
    rw [Nat.add_sub_of_le a.le] at b
    exact b.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) _)
  rw [sum_const,smul_eq_mul,card_range,sum_add_distrib,sum_const,smul_eq_mul,card_range] at v
  exact v.trans (Nat.add_le_add_right (shift_sum T P m) _)

def divided (T P : Finset ℕ) (a t : ℕ) :=
  T.filter fun x => a ∣ x ∧ x / a % 2^t ∈ P

theorem div_bound (T P : Finset ℕ) (a t : ℕ) :
    let m := a*2^t
    m*(divided T P a (t+1)).card ≤ T.card*P.card + m*(m*(breaks T).card) := by
  let m := a*2^t
  let Q := P.image (a * ·)
  have e : 2*m = a * 2^(t+1) := by unfold m; rw [pow_succ]; ring
  have sub : divided T P a (t+1) ⊆ T.filter (fun x => x%(2*m) ∈ Q) := by
    intro x hx
    obtain ⟨k,u,v⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨k,mem_image.mpr ⟨_,v,?_⟩⟩
    rw [e,← Nat.mul_mod_mul_left,Nat.mul_div_cancel' u]
  exact (Nat.mul_le_mul_left m (card_le_card sub)).trans ((shift_bound T Q m).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left T.card card_image_le) _))

#print axioms shift_bound
#print axioms div_bound
end Q1Sync
