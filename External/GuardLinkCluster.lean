-- Lean 4.30.0-rc2. A common real nonpivot landing carrying many expensive centers.
import GuardLinkHeavy
namespace GuardLinkCluster
open GuardLinkHeavy GuardLinkMean GuardDualTable GuardLinkFan GuardLinkSuffix GuardLinkCost
open GuardLinkTwinKeys GuardLinkLocalBins Finset Classical
noncomputable section
variable {n : ℕ} {F : Data n} {j r k : Fin (n+1)} {L R B : Finset ℕ} {z : ℕ}
variable {D : ℕ → Port n}
theorem forced (a : 2^128≤n) (l : F.h k<F.h r) (d : Ok F)
    (h : ∀ v∈R, Chosen F j r k L B z v (D v)) {C q m : ℕ}
    (p : 1<N n) (u : (used R D).card≤C*(N n-1)) (b : C*(q+m)<R.card) :
    ∃ y∈used R D, ∃ V⊆R,m<V.card ∧
    (∀ v∈V, (∃ i∈(D v).S, i≠(D v).i ∧ low (D v) i=y) ∧
      q<(nearby F r k D R v).card ∧
      ∀ f, GuardLinkPacked.cluster n (F.h k) f → q<GuardLinkPacked.fee F r k (src (D v)) f) ∧
    (∀ v∈V,∀ w∈V,src (D v)≤src (D w)+span n (F.h r) (F.h k)) := by
  let A := R \ cheap F r k D R q
  have H := scarce a l d h p u q
  have size : C*m<A.card := by
    have e := card_le_card_sdiff_add_card (s:=R) (t:=cheap F r k D R q)
    rw [mul_add] at b
    unfold A
    omega
  have sub : A⊆R := sdiff_subset
  have g := fun v t => h v (sub t)
  -- If every low had degree at most m, direct incidence counting would bound A.
  let T := fun v => ((D v).S.erase (D v).i).image (low (D v))
  let W := fun y => A.filter fun v => y∈T v
  have high : ∃ y∈used R D,m<(W y).card := by
    by_contra! r0
    have e (v) (t : v∈A) : T v=(used R D).filter fun y => y∈T v := by
      ext y
      exact ⟨fun p => mem_filter.mpr ⟨mem_biUnion.mpr ⟨v,sub t,p⟩,p⟩,fun p => (mem_filter.mp p).2⟩
    have H0 : A.card*(N n-1)≤C*m*(N n-1) := by
      calc
        _ ≤ ∑ v∈A,(T v).card := by
          rw [←smul_eq_mul,←sum_const]
          apply sum_le_sum
          intro v t
          have G := g v t
          have b := (ForestCoreSync.matching G.1.1.1.1.1.1.1.1 (D v).c (D v).c).2
          unfold T low
          rw [card_image_of_injOn (b.mono (coe_subset.mpr (erase_subset _ _))),card_erase_of_mem G.2.1]
          exact Nat.sub_le_sub_right G.1.1.1.2.2 _
        _ = ∑ y∈used R D,(W y).card := by
          simp_rw [W,card_filter]
          rw [sum_comm]
          exact sum_congr rfl fun v t => (congrArg card (e v t)).trans (card_filter ..)
        _ ≤ (used R D).card*m := by rw [←smul_eq_mul,←sum_const];exact sum_le_sum r0
        _ ≤ _ := by rw [mul_right_comm C];exact Nat.mul_le_mul_right _ u
    exact size.not_ge (Nat.le_of_mul_le_mul_right H0 (by omega))
  obtain ⟨y,t,e⟩ := high
  have own (v) (w : v∈W y) : ∃ i∈(D v).S, i≠(D v).i ∧ low (D v) i=y := by
    obtain ⟨i,s,f⟩ := mem_image.mp (mem_filter.mp w).2
    exact ⟨i,(mem_erase.mp s).2,(mem_erase.mp s).1,f⟩
  refine ⟨y,t,W y,(filter_subset ..).trans sub,e,?_,?_⟩
  · intro v r0
    have k0 := (mem_sdiff.mp (mem_filter.mp r0).1)
    have h0 := fun P => k0.2 (mem_filter.mpr ⟨k0.1,P⟩)
    exact ⟨own v r0,lt_of_not_ge (fun p => h0 (.inl p)),
      fun f b => lt_of_not_ge (fun p => h0 (.inr ⟨f,b,p⟩))⟩
  intro v r0 w s
  obtain ⟨x,i,_,f⟩ := own v r0
  obtain ⟨o,j0,_,b0⟩ := own w s
  exact diameter a l (g v (mem_filter.mp r0).1) (g w (mem_filter.mp s).1) i j0 (f.trans b0.symm)
#print axioms forced
end
end GuardLinkCluster
