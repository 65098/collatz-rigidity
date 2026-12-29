-- Lean 4.30.0-rc2. One rounded line, shared by all scales and all shells in a block.
import GuardMatchLines
namespace GuardMatchShared
open GuardMatchRows GuardMatchBlock GuardMatchPower GuardMatchLines ScaleMatching
open StripLines GuardClockReuse Filter GateTest Classical
noncomputable section
abbrev Family := ℕ × ℕ → Finset (ℕ × ℕ)
def volume (I : Finset (ℕ × ℕ)) (M : Family) :=
  ∑ i ∈ I, relative i.2 (M i).card
def strip (I : Finset (ℕ × ℕ)) (j : ℕ) (M : Family) :=
  (∀ i∈I, Labeled i.1 i.2 (M i)) ∧ ∃ t∈palette (last j), ∃ a : ℝ, 1/2≤a ∧ a≤2 ∧
    ∀ i∈I, ∀ p∈M i, Trace j i.1 i.2 p t a ∧ Line j t a p

theorem align {j : ℕ} {I : Finset (ℕ × ℕ)} (M : Family)
    (g : ∀ i∈I, i.1∈rows j ∧ Fits i.1 i.2 ∧ Labeled i.1 i.2 (M i)) :
    ∃ B : Family, strip I j B ∧ volume I M ≤ lossFactor (last j)*volume I B := by
  let P := palette (last j)
  let F := fun (t : Tag) (i : ℕ × ℕ) => (M i).filter (fun p => ∃ a, Trace j i.1 i.2 p t a)
  have ne : P.Nonempty := by
    refine ⟨(0,0,0),?_⟩
    simp [P,palette,StripClock.span]
  obtain ⟨t,v,z⟩ := Finset.exists_max_image P (fun u => volume I (F u)) ne
  have sub (i : ℕ × ℕ) : F t i ⊆ M i := Finset.filter_subset _ _
  refine ⟨F t,⟨?_,?_⟩,?_⟩
  · intro i m
    obtain ⟨⟨e,l,r⟩,b⟩ := (g i m).2.2
    exact ⟨⟨fun p y => e p (sub i y),l.mono (sub i),r.mono (sub i)⟩,fun p y => b p (sub i y)⟩
  · refine ⟨t,v,?_⟩
    by_cases o : ∃ i∈I, (F t i).Nonempty
    · obtain ⟨i,m,p,y⟩ := o
      obtain ⟨a,w⟩ := (Finset.mem_filter.mp y).2
      obtain ⟨f,r,_⟩ := g i m
      have l := line f r w
      refine ⟨a,l.1,l.2.1,fun b h q x => ?_⟩
      obtain ⟨c,u⟩ := (Finset.mem_filter.mp x).2
      obtain ⟨k,s,_⟩ := g b h
      have e := equal r s w u
      subst c
      exact ⟨u,(line k s u).2.2⟩
    exact ⟨1,by norm_num,by norm_num,fun i m p y => False.elim (o ⟨i,m,p,y⟩)⟩
  have w := Finset.sum_le_sum z
  rw [Finset.sum_const,nsmul_eq_mul,show P.card=lossFactor (last j) by simp [P,palette,lossFactor]] at w
  apply le_trans _ w
  unfold volume
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro i m
  obtain ⟨l,f,g⟩ := g i m
  have c : M i ⊆ P.biUnion (fun u => F u i) := by
    intro p y
    obtain ⟨u,b,a⟩ := GuardMatchLines.tag (p:=p) l f (g.1.1 p y)
    exact Finset.mem_biUnion.mpr ⟨u,b,Finset.mem_filter.mpr ⟨y,a⟩⟩
  unfold relative
  rw [← Finset.sum_div,← Nat.cast_sum]
  exact div_le_div_of_nonneg_right
    (Nat.cast_le.mpr ((Finset.card_le_card c).trans Finset.card_biUnion_le)) (by positivity)

theorem forced (bad : ∃ x, 0<x ∧ ¬Converges x) (b : ℕ → ℝ) (s : Summable b) :
    ∃ᶠ j in atTop, ∀ D : Finset ℕ, D.Nonempty → (∀ n∈D, Allowed j n) →
      ∃ B : Family, strip (rows j ×ˢ D) j B ∧
        D.card*b j < W j * (lossFactor (last j):ℝ) * volume (rows j ×ˢ D) B := by
  apply ((GuardMatchBlock.forced bad b s).and_eventually room).mono
  rintro j ⟨a,r⟩ D ne v
  have y (n : ℕ) : ∃ M : ℕ → Finset (ℕ × ℕ), n∈D →
      (∀ h∈rows j, Labeled h n (M h)) ∧ b j < W j * group j (fun _ => n) M := by
    by_cases l : n∈D
    · obtain ⟨M,f⟩ := a (fun _ => n) (fun _ _ => v n l)
      exact ⟨M,fun _ => f⟩
    exact ⟨fun _ => ∅,fun z => (l z).elim⟩
  choose M u using y
  let F : Family := fun i => M i.2 i.1
  have f (i : ℕ × ℕ) (q : i ∈ rows j ×ˢ D) :
      i.1∈rows j ∧ Fits i.1 i.2 ∧ Labeled i.1 i.2 (F i) := by
    obtain ⟨h,l⟩ := Finset.mem_product.mp q
    exact ⟨h,(r i.1 h i.2 (v _ l)).1,(u _ l).1 _ h⟩
  obtain ⟨B,t,g⟩ := align F f
  refine ⟨B,t,?_⟩
  rw [mul_assoc]
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left g (Nat.cast_nonneg _))
  unfold volume
  rw [Finset.sum_product,Finset.sum_comm,Finset.mul_sum,← nsmul_eq_mul,← Finset.sum_const]
  exact Finset.sum_lt_sum_of_nonempty ne fun n m => (u n m).2

#print axioms align
#print axioms forced
end
end GuardMatchShared
