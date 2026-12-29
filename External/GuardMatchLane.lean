-- Lean 4.30.0-rc2. Moving output scales yield globally disjoint labeled matchings.
import GuardMatchShared
namespace GuardMatchLane
open GuardMatchRows GuardMatchBlock GuardMatchPower GuardMatchLines GuardMatchShared
open StripLines GuardClockReuse GuardClockShift ScaleMatching Filter GateTest Classical
noncomputable section

def pick (j h : ℕ) := (2^j+3)/4+3*(h/32)
def lane (j r : ℕ) := (rows j).filter (fun h => h%32=r)
def idx (j r : ℕ) := (lane j r).image (fun h => (h,pick j h))

theorem ok {j h : ℕ} (l : 4≤j) (m : h∈rows j) : Allowed j (pick j h) := by
  obtain ⟨v,u⟩ := Finset.mem_Ico.mp m
  rw [pow_succ] at u
  have := Nat.pow_le_pow_right (by decide : 0<2) l
  unfold Allowed pick;omega

theorem spec {j r : ℕ} {i : ℕ × ℕ} (m : i∈idx j r) :
    i.1∈rows j ∧ i.1%32=r ∧ i.2=pick j i.1 := by
  obtain ⟨h,q,rfl⟩ := Finset.mem_image.mp m
  exact ⟨(Finset.mem_filter.mp q).1,(Finset.mem_filter.mp q).2,rfl⟩

theorem unique {j r y : ℕ} {i k : ℕ × ℕ} (a : i∈idx j r) (b : k∈idx j r)
    (p : Bin i.2 y) (q : Bin k.2 y) : i=k := by
  obtain ⟨_,e,f⟩ := spec a
  obtain ⟨_,g,u⟩ := spec b
  have := separate p q
  have := separate q p
  unfold pick at f u
  exact Prod.ext (by omega) (by omega)

def incidence (B : Family) (i : ℕ × ℕ) (y : ℕ) := ∃ p∈B i, p.1=y ∨ p.2=y

theorem used {i : ℕ × ℕ} {B : Family} {y : ℕ} (a : Fits i.1 i.2)
    (l : Labeled i.1 i.2 (B i)) (p : incidence B i y) : Bin i.2 y := by
  obtain ⟨e,u,v⟩ := p
  obtain ⟨x,t,b,g⟩ := l.1.1 e u
  have r := location a (y:=e.1) (z:=e.2) ⟨x,t,b.1,g⟩
  rcases v with rfl|rfl
  · exact r.1
  exact r.2

theorem select (j : ℕ) (M : ℕ → Finset (ℕ × ℕ)) : ∃ r<32,
    group j (pick j) M ≤ 32*volume (idx j r) (fun i => M i.1) := by
  let v := fun h => relative (pick j h) (M h).card
  let u := fun r => ∑ h ∈ lane j r, v h
  obtain ⟨r,e,g⟩ := Finset.exists_max_image (Finset.range 32) u ⟨0,by decide⟩
  refine ⟨r,Finset.mem_range.mp e,?_⟩
  have a := Finset.sum_le_sum g
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_range] at a
  norm_num at a
  unfold volume idx
  rw [Finset.sum_image (by intro i _ k _ l;exact congrArg Prod.fst l)]
  apply le_trans _ a
  unfold u lane
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.sum_eq_single_of_mem (i%32) (Finset.mem_range.mpr (Nat.mod_lt _ (by decide)))]
  · simp [v]
  intro k _ t; exact if_neg (Ne.symm t)

theorem forced (bad : ∃ x, 0<x ∧ ¬Converges x) (b : ℕ → ℝ) (s : Summable b) :
    ∃ᶠ j in atTop, ∃ r<32, ∃ B : Family, strip (idx j r) j B ∧
      (∀ i∈idx j r, ∀ k∈idx j r, ∀ y, incidence B i y → incidence B k y → i=k) ∧
      b j < 32*W j*(lossFactor (last j):ℝ)*volume (idx j r) B := by
  apply ((GuardMatchBlock.forced bad b s).and_eventually
    (room.and (eventually_ge_atTop 4))).mono
  rintro j ⟨w,t,l⟩
  obtain ⟨M,g,u⟩ := w (pick j) (fun _ a => ok l a)
  obtain ⟨r,p,v⟩ := select j M
  have f (i : ℕ × ℕ) (m : i∈idx j r) : Fits i.1 i.2 := by
    obtain ⟨a,_,e⟩ := spec m
    rw [e];exact (t _ a _ (ok l a)).1
  obtain ⟨B,z,a⟩ := align (j:=j) (I:=idx j r) (fun i => M i.1)
    (fun i m => ⟨(spec m).1,f i m,by rw [(spec m).2.2];exact g _ (spec m).1⟩)
  refine ⟨r,p,B,z,fun i m k n y q c =>
    unique m n (used (f i m) (z.1 i m) q) (used (f k n) (z.1 k n) c),?_⟩
  apply u.trans_le
  apply le_trans (mul_le_mul_of_nonneg_left (v.trans (mul_le_mul_of_nonneg_left a
    (by norm_num : (0:ℝ)≤32))) (Nat.cast_nonneg _))
  exact le_of_eq (by ring)
#print axioms unique
#print axioms forced
end
end GuardMatchLane
