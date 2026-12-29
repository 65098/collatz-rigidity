-- Lean 4.30.0-rc2. A single rounded line tested on distinct integer inputs.
import GuardMatchLane
namespace GuardMatchHarmonic
open GuardMatchRows GuardMatchLines GuardMatchLane GuardMatchShared GuardMatchPower
open GuardClockReuse StripLines GateTest Filter Classical
noncomputable section

def points (I : Finset (ℕ × ℕ)) (B : Family) :=
  I.biUnion fun i => (B i).image Prod.fst

def weight (Y : Finset ℕ) := ∑ y∈Y, 1/(y:ℝ)

theorem price {j r : ℕ} {B : Family} (l : 4≤j)
    (f : ∀ h∈rows j, ∀ n, Allowed j n → Fits h n)
    (a : strip (idx j r) j B)
    (d : ∀ i∈idx j r, ∀ k∈idx j r, ∀ y, incidence B i y → incidence B k y → i=k) :
    volume (idx j r) B ≤ 4*weight (points (idx j r) B) := by
  have e : ((idx j r : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)).PairwiseDisjoint
      (fun i => (B i).image Prod.fst) := by
    intro i m k n h
    apply Finset.disjoint_left.mpr
    intro y q t
    obtain ⟨p,s,u⟩ := Finset.mem_image.mp q
    obtain ⟨b,g,v⟩ := Finset.mem_image.mp t
    exact h (d _ m _ n _ ⟨_,s,.inl u⟩ ⟨_,g,.inl v⟩)
  unfold weight points
  rw [Finset.sum_biUnion e,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i m
  have g := a.1 i m
  obtain ⟨p,_,q⟩ := spec m
  have u := f _ p _ (show Allowed j i.2 by rw [q];exact ok l p)
  rw [Finset.sum_image g.1.2.1,Finset.mul_sum]
  unfold relative
  rw [show ((B i).card:ℝ)/2^i.2 = ∑ _x∈B i, (1:ℝ)/2^i.2 by simp [div_eq_mul_inv]]
  apply Finset.sum_le_sum
  intro x b
  have t := used u g (B:=B) (y:=x.1) ⟨x,b,.inl rfl⟩
  have pos : (0:ℝ)<x.1 := by
    have := t.1
    have := Nat.two_pow_pos i.2
    exact_mod_cast (by omega : 0<x.1)
  rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) pos,one_mul]
  have c := t.2
  rw [pow_add,mul_comm] at c
  exact_mod_cast c.le

def On (j : ℕ) (t : Tag) (a : ℝ) (y : ℕ) :=
  ∃ h∈rows j, ∃ z, GuardClockThin.ThinEdge h (pick j h) y z ∧
    Trace j h (pick j h) (y,z) t a ∧ Line j t a (y,z) ∧ Converges y ∧ ¬Converges z

theorem forced (bad : ∃ x, 0<x ∧ ¬Converges x) (b : ℕ → ℝ) (s : Summable b) :
    ∃ᶠ j in atTop, ∃ t∈palette (last j), ∃ a : ℝ, 1/2≤a ∧ a≤2 ∧
      ∃ Y : Finset ℕ, (∀ y∈Y, On j t a y) ∧
        b j < 128*W j*(lossFactor (last j):ℝ)*weight Y := by
  apply ((GuardMatchLane.forced bad b s).and_eventually (room.and
    (eventually_ge_atTop 4))).mono
  rintro j ⟨⟨r,_,B,u,d,v⟩,f,l⟩
  have g := price l (fun i m n a => (f i m n a).1) u d
  obtain ⟨w,t,k,a,x,y,z⟩ := u
  refine ⟨t,k,a,x,y,points (idx j r) B,?_,?_⟩
  · intro o m
    obtain ⟨i,p,q⟩ := Finset.mem_biUnion.mp m
    obtain ⟨⟨c,b'⟩,j',rfl⟩ := Finset.mem_image.mp q
    obtain ⟨v,_,e⟩ := spec p
    have q := (w i p).1.1 _ j'
    have s := z i p _ j'
    obtain ⟨_,_,_,_,_,l,r⟩ := q
    refine ⟨i.1,v,b',?_⟩
    rw [← e]
    exact ⟨(w i p).1.1 _ j',s.1,s.2,l,r⟩
  apply v.trans_le
  apply (mul_le_mul_of_nonneg_left g (by positivity : (0:ℝ)≤32*W j*(lossFactor (last j):ℝ))).trans
  exact le_of_eq (by ring)

theorem enough (b : ℕ → ℝ) (s : Summable b)
    (bound : ∀ᶠ j in atTop, ∀ t∈palette (last j), ∀ a : ℝ, 1/2≤a → a≤2 →
      ∀ Y : Finset ℕ, (∀ y∈Y, On j t a y) →
        128*W j*(lossFactor (last j):ℝ)*weight Y ≤ b j) :
    ∀ x, 0<x → Converges x := by
  intro x p
  by_contra e
  obtain ⟨j,⟨t,k,a,u,v,Y,g,w⟩,h⟩ := ((forced ⟨x,p,e⟩ b s).and_eventually bound).exists
  exact w.not_ge (h t k a u v Y g)

#print axioms forced
#print axioms enough
end
end GuardMatchHarmonic
