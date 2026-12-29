-- Lean 4.30.0-rc2. Simultaneous disjointness of post-landing traces
-- and normalized phase indices, on the same witnesses.
import StripGateWide
namespace StripGatePacking
open StripGatePixel StripGateWide ForestGateFamily ForestGatePacking ForestGateUniversal
open GateTest FloorVisits CrossScale Clock24 IslandPortPostFork Filter Finset Classical
noncomputable section
def tags (n y : ℕ) (m z : ℕ → ℕ) (j : ℕ) :=
  phase j (bits n) (z j) (m j) (odds (prefixAt y j) (m j))

def stamped (n : ℕ) (T E : Finset ℕ) :=
  ∃ (y : ℕ) (I : Finset ℕ) (m z : ℕ → ℕ), I.card=n+1 ∧ T=I.image z ∧
    E=I.image (tags n y m z) ∧ Set.InjOn (tags n y m z) (I:Set ℕ) ∧
    (∀ j∈I, (n+1)^6+1≤j ∧ j≤(n+2)^6 ∧ prefixAt y j∈IslandPortDigitGate.pool j ∧
      Landing (2^height n) (prefixAt y j) (z j) (m j) ∧ 0<m j ∧ m j≤6*j) ∧
    (∀ j∈I, ∀ k∈I, ∀ i t, run (prefixAt y j) i ≠ run ((prefixAt y k)+1) t) ∧
    ∀ j∈I, ∀ k∈I, k<j → ∀ i≤m j+extra n, ∀ t≤m k+extra n,
      run (prefixAt y j) i ≠ run (prefixAt y k) t

theorem forget {n : ℕ} {T E : Finset ℕ} (p : stamped n T E) : bundle n T := by
  obtain ⟨y,I,m,z,c,e,_,_,u⟩ := p
  exact ⟨y,I,m,z,c,e,u⟩

theorem chooseOne {n : ℕ} (a : 20≤n) {Z F : Finset ℕ} (p : Free n Z F) :
    ∃ T E : Finset ℕ, T⊆candidates n ∧ T.card=n+1 ∧ E.card=n+1 ∧
      Disjoint T Z ∧ Disjoint E F ∧ stamped n T E := by
  obtain ⟨y,J,c,f⟩ := p
  obtain ⟨I,u,l⟩ := le_card_iff_exists_subset_card.mp (show n+1≤J.card from c)
  have g (j) (v : j∈I) := f j (u v)
  have r (j) (v : j∈I) := ForestGatePaths.single a (g j v).1.1 (g j v).1.2 (g j v).2.1
  choose! m z h using r
  have w (j) (v : j∈I) := (g j v).2.2.2 (m j) (z j) (h j v).1
  have e (j) (v : j∈I) (k) (t : k∈I) (o : k<j) :=
    ForestGatePaths.apart a (g k t).1.1 (g j v).1.2 o (g j v).2.1 (g k t).2.1 (h j v).1 (h k t).1
  have ne (j) (v : j∈I) (k) (t : k∈I) (o : k<j) : z j≠z k := by
    rw [← (h j v).1.1,← (h k t).1.1]
    exact e j v k t o _ (Nat.le_add_right ..) _ (Nat.le_add_right ..)
  have ik : Set.InjOn z (I:Set ℕ) := by
    intro j v k t q
    rcases lt_trichotomy j k with b|b|b
    · exact (ne k t j v b q.symm).elim
    · exact b
    exact (ne j v k t b q).elim
  let R := tags n y m z
  have diff (j) (v : j∈I) (k) (t : k∈I) (o : k<j) : R j≠R k := by
    intro q
    have b : prefixAt y j%2^(k+1) = prefixAt y k :=
      Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega : k+1≤j+1))
    have t1 := params a (g j v).1
    apply StripGateRepeat.distinct (y:=prefixAt y j) (p:=R j) o
      (Finset.mem_sdiff.mp (g j v).2.1).1 (by rw [b];exact (Finset.mem_sdiff.mp (g k t).2.1).1)
      (g j v).2.2.1 t1.1 (params a (g k t).1).1 t1.2.1
    · exact ⟨z j,m j,(h j v).1,mem_singleton_self _⟩
    rw [b,q]
    exact ⟨z k,m k,(h k t).1,mem_singleton_self _⟩
  have ir : Set.InjOn R (I:Set ℕ) := by
    intro j v k t q
    rcases lt_trichotomy j k with b|b|b
    · exact (diff k t j v b q.symm).elim
    · exact b
    exact (diff j v k t b q).elim
  refine ⟨I.image z,I.image R,?_,(card_image_of_injOn ik).trans l,
    (card_image_of_injOn ir).trans l,?_,?_,y,I,m,z,l,rfl,rfl,ir,?_,?_,e⟩
  · intro x s
    obtain ⟨j,v,rfl⟩ := mem_image.mp s
    exact mem_range.mpr (Nat.lt_succ_of_le (h j v).1.2.1)
  · apply disjoint_left.mpr
    intro x s
    obtain ⟨j,v,rfl⟩ := mem_image.mp s
    exact (w j v).1
  · apply disjoint_left.mpr
    intro x s
    obtain ⟨j,v,rfl⟩ := mem_image.mp s
    exact (w j v).2
  · exact fun j v => ⟨(g j v).1.1,(g j v).1.2,(g j v).2.1,h j v⟩
  intro j v k t i s
  have edge (k) (b : k∈I) :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp (g k b).2.1).1).1).1).2.2
  exact OrbitBoundary.disjoint (edge j v).1 (edge k t).2 i s

def joint (n d R : ℕ) :=
  ∃ f g : ℕ → Finset ℕ,
    (∀ i<R, f i⊆candidates n ∧ (f i).card=n+1 ∧ (g i).card=n+1 ∧ stamped n (f i) (g i)) ∧
    ∀ i<R, ∀ j<R, i≠j →
      Disjoint ((f i).biUnion (trace d)) ((f j).biUnion (trace d)) ∧ Disjoint (g i) (g j)

theorem pack {n d R : ℕ} (a : 20≤n) (d0 : 0<d)
    (v : ∀ Z F : Finset ℕ, Z.card≤cap n → F.card≤cap n → Free n Z F)
    (cost : d*(R*(n+1)*d*fee d) ≤ cap n) : joint n d R := by
  induction R with
  | zero => exact ⟨fun _ => ∅,fun _ => ∅,by simp⟩
  | succ R ih =>
    obtain ⟨f,g,h,k⟩ := ih (le_trans (by gcongr; omega) cost)
    let U := (range R).biUnion fun i => (f i).biUnion (trace d)
    have size : U.card ≤ R*(n+1)*d := by
      apply card_biUnion_le.trans
      apply (sum_le_card_nsmul _ _ ((n+1)*d) (fun i hi => ?_)).trans_eq
      · rw [smul_eq_mul,card_range,mul_assoc]
      apply card_biUnion_le.trans
      apply (sum_le_card_nsmul _ _ d (fun _ _ => card_image_le.trans (card_range _).le)).trans_eq
      rw [smul_eq_mul,(h i (mem_range.mp hi)).2.1]
    let Z := (candidates n).filter fun x => ¬Disjoint (trace d x) U
    have small : Z.card ≤ cap n := by
      apply (price (candidates n) U d).trans
      apply le_trans _ cost
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (size.trans
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_succ R)))))
    let F := (range R).biUnion g
    have sizeF : F.card ≤ R*(n+1) := by
      apply card_biUnion_le.trans
      apply (sum_le_card_nsmul _ _ (n+1) (fun i hi => (h i (mem_range.mp hi)).2.2.1.le)).trans_eq
      rw [smul_eq_mul,card_range]
    have k0 : F.card ≤ cap n := by
      have pf : 0<fee d := by unfold fee; positivity
      exact sizeF.trans ((Nat.mul_le_mul_right _ (Nat.le_succ R)).trans
        ((Nat.le_mul_of_pos_right _ d0).trans ((Nat.le_mul_of_pos_right _ pf).trans
          ((Nat.le_mul_of_pos_left _ d0).trans cost))))
    obtain ⟨T,E,s,c,e,b,l,w⟩ := chooseOne a (v Z F small k0)
    have sep (i : ℕ) (r : i<R) :
        Disjoint (T.biUnion (trace d)) ((f i).biUnion (trace d)) ∧ Disjoint E (g i) := by
      refine ⟨?_,l.mono_right (subset_biUnion_of_mem g (mem_range.mpr r))⟩
      apply disjoint_left.mpr
      intro x hx hx'
      obtain ⟨y,hy,m⟩ := mem_biUnion.mp hx
      exact disjoint_left.mp b hy (Finset.mem_filter.mpr ⟨s hy,fun q =>
        disjoint_left.mp q m (mem_biUnion.mpr ⟨i,mem_range.mpr r,hx'⟩)⟩)
    refine ⟨fun i => if i=R then T else f i,fun i => if i=R then E else g i,?_,?_⟩
    · intro i hi
      by_cases u : i=R
      · simp only [if_pos u]; exact ⟨s,c,e,w⟩
      simp only [if_neg u]; exact h i (by omega)
    intro i hi j hj ij
    by_cases u : i=R <;> by_cases t : j=R
    · omega
    · simp only [if_pos u,if_neg t]; exact sep j (by omega)
    · simp only [if_neg u,if_pos t]
      have m := sep i (by omega)
      exact ⟨m.1.symm,m.2.symm⟩
    simp only [if_neg u,if_neg t]
    exact k i (by omega) j (by omega) ij

theorem forced (bad : ∃ x, 0<x ∧ ¬Converges x) :
    ∃ᶠ n in atTop, joint n (extra n+1) (copies n) := by
  apply ((StripGateWide.forced bad).and_eventually
    (ForestGateCapacity.pack.and (eventually_ge_atTop 20))).mono
  rintro n ⟨v,c,a⟩
  exact pack a (Nat.succ_pos _) v c

theorem original {n} (p : joint n (extra n+1) (copies n)) : ForestGatePacking.packed n := by
  obtain ⟨f,g,h,k⟩ := p
  exact ⟨f,fun i a => ⟨(h i a).1,(h i a).2.1,forget (h i a).2.2.2⟩,fun i a j b t => (k i a j b t).1⟩

#print axioms chooseOne
#print axioms pack
#print axioms forced
#print axioms original
end
end StripGatePacking
