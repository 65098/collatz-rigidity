-- Lean 4.30.0-rc2. Preserve a common multiplicative depth across rows.
import GuardMatchHarmonic
import JointClock
namespace GuardMatchDepth
open GuardMatchRows GuardMatchBlock GuardMatchPower GuardMatchLines GuardMatchShared
open StripLines GuardClockReuse Filter GateTest Classical
noncomputable section

def Q (j : ℕ) := 2^(j-2)
def pick (j h : ℕ) := Q j+h%Q j
def slot (j h : ℕ) := (h/Q j,h%3)
def pool := Finset.Ico 4 8 ×ˢ Finset.range 3
def lane (j : ℕ) (r : ℕ × ℕ) := (rows j).filter (fun h => slot j h=r)
def idx (j : ℕ) (r : ℕ × ℕ) := (lane j r).image (fun h => (h,pick j h))
def depth (j : ℕ) (r : ℕ × ℕ) := Q j*r.1-Q j

theorem ok {j h : ℕ} (l : 2≤j) (m : h∈rows j) :
    Allowed j (pick j h) ∧ slot j h∈pool := by
  obtain ⟨v,u⟩ := Finset.mem_Ico.mp m
  have a : 2^j=4*Q j := by unfold Q;rw [← show (2:ℕ)^2=4 by rfl,← pow_add,Nat.add_sub_of_le l]
  rw [pow_succ] at u
  have q : 0<Q j := Nat.two_pow_pos _
  have := Nat.mod_lt h q
  unfold Allowed pick pool slot
  simp only [Finset.mem_product,Finset.mem_Ico,Finset.mem_range,Nat.le_div_iff_mul_le q,
    Nat.div_lt_iff_lt_mul q]
  omega

theorem spec {j : ℕ} {r i : ℕ × ℕ} (m : i∈idx j r) :
    i.1∈rows j ∧ i.1%3=r.2 ∧ i.2=pick j i.1 ∧ i.1-i.2=depth j r := by
  obtain ⟨h,q,rfl⟩ := Finset.mem_image.mp m
  obtain ⟨x,rfl⟩ := Finset.mem_filter.mp q
  refine ⟨x,rfl,rfl,?_⟩
  change h-(Q j+h%Q j)=Q j*(h/Q j)-Q j
  have := Nat.mod_add_div h (Q j)
  omega

theorem unique {j y : ℕ} {r i k : ℕ × ℕ} (a : i∈idx j r) (b : k∈idx j r)
    (u : i.2≤ i.1) (v : k.2≤k.1) (p : Bin i.2 y) (q : Bin k.2 y) : i=k := by
  obtain ⟨_,e,_,f⟩ := spec a
  obtain ⟨_,g,_,w⟩ := spec b
  have := separate p q
  have := separate q p
  exact Prod.ext (by omega) (by omega)

theorem select (j : ℕ) (l : 2≤j) (M : ℕ → Finset (ℕ × ℕ)) : ∃ r∈pool,
    group j (pick j) M ≤ 12*volume (idx j r) (fun i => M i.1) := by
  let v := fun h => relative (pick j h) (M h).card
  let u := fun r => ∑ h ∈ lane j r, v h
  obtain ⟨r,e,g⟩ := Finset.exists_max_image pool u ⟨(4,0),by decide⟩
  refine ⟨r,e,?_⟩
  have a := Finset.sum_le_sum g
  rw [Finset.sum_const,nsmul_eq_mul,show pool.card=12 by decide] at a
  norm_num at a
  unfold volume idx
  rw [Finset.sum_image (by intro i _ k _ l;exact congrArg Prod.fst l)]
  apply le_trans _ a
  unfold u lane
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro i m
  rw [Finset.sum_eq_single_of_mem (slot j i) (ok l m).2]
  · simp [v]
  intro k _ t; exact if_neg (Ne.symm t)

theorem forced (bad : ∃ x, 0<x ∧ ¬Converges x) (b : ℕ → ℝ) (s : Summable b) :
    ∃ᶠ j in atTop, ∃ r∈pool, ∃ B : Family, strip (idx j r) j B ∧
      (∀ i∈idx j r, Fits i.1 i.2) ∧
      b j < 12*W j*(lossFactor (last j):ℝ)*volume (idx j r) B := by
  apply ((GuardMatchBlock.forced bad b s).and_eventually
    (room.and (eventually_ge_atTop 2))).mono
  rintro j ⟨w,t,l⟩
  obtain ⟨M,g,u⟩ := w (pick j) (fun _ a => (ok l a).1)
  obtain ⟨r,p,v⟩ := select j l M
  have f (i : ℕ × ℕ) (m : i∈idx j r) : Fits i.1 i.2 := by
    obtain ⟨a,_,e,_⟩ := spec m
    rw [e];exact (t _ a _ (ok l a).1).1
  obtain ⟨B,z,a⟩ := align (j:=j) (I:=idx j r) (fun i => M i.1)
    (fun i m => ⟨(spec m).1,f i m,by rw [(spec m).2.2.1];exact g _ (spec m).1⟩)
  refine ⟨r,p,B,z,f,?_⟩
  apply u.trans_le
  apply le_trans (mul_le_mul_of_nonneg_left (v.trans (mul_le_mul_of_nonneg_left a
    (by norm_num : (0:ℝ)≤12))) (Nat.cast_nonneg _))
  exact le_of_eq (by ring)
#print axioms forced
end
end GuardMatchDepth
