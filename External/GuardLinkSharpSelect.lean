-- Lean 4.30.0-rc2. Select across all pairs of positions, including distinct coordinates.
import GuardLinkSharpMass
namespace GuardLinkSharpSelect
open ForestGateFamily Finset Classical GuardDualTable GuardDualSlope
open IslandPortRatioDirectPack IslandPortRatioFutureAvoid Clock24 CrossScale
open GuardLinkSharpBall GuardLinkSharpMass ForestSharpDelay
variable {n : ℕ} {D : ℕ → Data n}

theorem chooseSet {ι : Type} [Fintype ι] [Nonempty ι] (V : Finset ℕ) (E : ι → ℕ → ℕ → Prop)
    [∀ j i,DecidablePred (E j i)] (m r : ℕ)
    (refl : ∀ i,∃ j,E j i i) (flip : ∀ j i k,E j i k → E j k i)
    (h : ∀ j,∀ i∈V,(V.filter fun k => E j i k).card≤m)
    (p : Fintype.card ι*m*r<V.card) :
    ∃ U⊆V,r<U.card ∧ ∀ i∈U,∀ k∈U,i≠k → ∀ j,¬E j i k := by
  induction r with
  | zero =>
    obtain ⟨x,X⟩ := card_pos.mp (show 0<V.card by simpa using p)
    exact ⟨{x},singleton_subset_iff.mpr X,by simp,by simp⟩
  | succ r ih =>
    rw [Nat.mul_succ] at p
    obtain ⟨U,s,c,g⟩ := ih (by omega)
    by_cases b : r+1<U.card
    · exact ⟨U,s,b,g⟩
    let B := fun j i => V.filter fun k => E j i k
    let W := (univ : Finset ι).biUnion fun j => U.biUnion (B j)
    have l : W.card ≤ Fintype.card ι*m*(r+1) := by
      calc
        _ ≤ ∑ j : ι, (U.biUnion (B j)).card := card_biUnion_le
        _ ≤ ∑ _j : ι, ∑ _i ∈ U, m := by
          refine sum_le_sum fun j _ => card_biUnion_le.trans ?_
          exact sum_le_sum fun i I => h j i (s I)
        _ = _ := by simp [show U.card=r+1 by omega]; ring
    rw [Nat.mul_succ] at l
    obtain ⟨x,X,Y⟩ := not_subset.mp (show ¬V⊆W from fun t => by have := card_le_card t; omega)
    have fresh (j : ι) (i) (I : i∈U) : ¬E j i x := by
      intro e
      exact Y (mem_biUnion.mpr ⟨j,mem_univ _,mem_biUnion.mpr ⟨i,I,mem_filter.mpr ⟨X,e⟩⟩⟩)
    obtain ⟨j,J⟩ := refl x
    have out : x∉U := fun I => fresh j x I J
    refine ⟨insert x U,insert_subset X s,by rw [card_insert_of_notMem out]; omega,?_⟩
    intro i I k K e z
    rcases mem_insert.mp I with rfl|Ii <;> rcases mem_insert.mp K with rfl|Kk
    · exact False.elim (e rfl)
    · exact fun t => fresh z k Kk (flip z _ _ t)
    · exact fresh z i Ii
    exact g i Ii k Kk e z

def Diff (n x y : ℕ) := (range (len n)).filter fun r =>
  run x (start n+r)%2≠run y (start n+r)%2

theorem different {x y : ℕ} (e : ¬near n (run x (start n)) (run y (start n))) :
    GuardLinkSharpBall.gap n<(Diff n x y).card := by
  let A := (range (len n)).filter fun r =>
    run (run y (start n)) r%2=run (run x (start n)) r%2
  have h : A.card+GuardLinkSharpBall.gap n<len n := lt_of_not_ge e
  have t : Diff n x y=range (len n) \ A := by
    ext i
    simp only [Diff,A,mem_filter,Clock24.shifted]
    grind
  rw [t,card_sdiff_of_subset (show A⊆range (len n) from filter_subset ..),card_range]
  omega

def Diverse (D : ℕ → Data n) (U : Finset ℕ) :=
  ∀ i∈U,∀ k∈U,i≠k → ∀ l b j c,
    GuardLinkSharpBall.gap n<(Diff n (out (D i) l b) (out (D k) j c)).card

theorem extract (a : 2^128≤n) (p : Pool D) (r : ∀ i<sizeN n,Stable (D i))
    {V : Finset ℕ} (s : V⊆range (sizeN n)) (d : 2^(2015*height n/10000)<V.card)
    (q : ∀ i∈V,∀ j∈V,∀ l b,
      run (out (D i) l b) (height n)=run (out (D j) l b) (height n) ∧
      odds (out (D i) l b) (height n)=odds (out (D j) l b) (height n)) :
    ∃ U⊆V,2^(8*height n/1000000)<U.card ∧ Apart D U ∧ Diverse D U := by
  let F := fun (j : Pos n) i => run (out (D i) j.1.1 j.1.2) j.2.val
  let E := fun (z : Pos n × Pos n) i k =>
    (F z.1 i=F z.2 k ∨ near n (state D z.1.1 i) (state D z.2.1 k)) ∨
    (F z.1 k=F z.2 i ∨ near n (state D z.1.1 k) (state D z.2.1 i))
  have small (j : Pos n) (y : ℕ) : (V.filter fun k => F j k=y).card≤cost n := by
    apply le_trans _ (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))
    apply ForestSharpFiber.cap a p r (t:=j.2.val) (by have := j.2.isLt;unfold start at *;omega)
      ((filter_subset ..).trans s) j.1.1 j.1.2
    · intro k K m M
      exact (mem_filter.mp K).2.trans (mem_filter.mp M).2.symm
    intro k K m M
    exact (q k (mem_filter.mp K).1 m (mem_filter.mp M).1 _ _).2
  have charge (j : Pos n) (x y : ℕ) :
      (V.filter fun k => F j k=y ∨ near n x (state D j.1 k)).card≤cost n+cost n := by
    rw [filter_or]
    exact (card_union_le ..).trans (Nat.add_le_add (small j y)
      (GuardLinkSharpMass.mass a p r s j.1 (fun i I k K => q i I k K _ _) x))
  have cap (z : Pos n × Pos n) (i) (_ : i∈V) :
      (V.filter (E z i)).card≤4*cost n := by
    unfold E
    rw [filter_or,show 4*cost n=(cost n+cost n)+(cost n+cost n) by omega]
    apply (card_union_le ..).trans
    apply Nat.add_le_add
    · simp_rw [eq_comm (a:=F z.1 i)]
      exact charge _ _ _
    apply le_trans _ (charge z.1 (state D z.2.1 i) (F z.2 i))
    apply card_le_card
    intro k K
    exact mem_filter.mpr ⟨(mem_filter.mp K).1,(mem_filter.mp K).2.imp id GuardLinkSharpBall.symm⟩
  have self (i : ℕ) : ∃ z,E z i i := by
    let j : Pos n := ((0,false),⟨0,Nat.zero_lt_succ _⟩)
    exact ⟨(j,j),Or.inl (Or.inl rfl)⟩
  obtain ⟨U,u,g,w⟩ := chooseSet V E _ _ self (fun _ _ _ h => Or.symm h) cap
    ((GuardLinkSharpMass.price a).trans_lt d)
  refine ⟨U,u,g,?_,?_⟩
  · intro i I j J e l b k c x y X Y h
    exact w i I j J e (((l,b),⟨x,by unfold start;omega⟩),((k,c),⟨y,by unfold start;omega⟩))
      (Or.inl (Or.inl h))
  intro i I j J e l b k c
  apply different
  intro H
  exact w i I j J e (((l,b),⟨0,Nat.zero_lt_succ _⟩),((k,c),⟨0,Nat.zero_lt_succ _⟩))
    (Or.inl (Or.inr H))
#print axioms extract
end GuardLinkSharpSelect
