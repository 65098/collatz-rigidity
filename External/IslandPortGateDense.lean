-- Lean 4.30.0-rc2. Reserve lower gate destinations, not all inverse paths.
import IslandPortGateDest
namespace IslandPortGateDense
open ForestGateFamily ForestGateUniversal IslandPortGateNormal IslandPortGateLists IslandPortGateDest
open ForestGatePacking GateTest FloorVisits CrossScale Clock24 Finset Classical Filter
noncomputable section

theorem universal (bad : ∃ x, 0<x ∧ ¬Converges x) :
    ∃ᶠ n in atTop, ∀ Z : Finset ℕ, Z.card≤many n*(n+1) → available n Z := by
  by_contra fail
  obtain ⟨N,h⟩ := eventually_atTop.mp ((not_frequently.mp fail).and (eventually_ge_atTop (2^128)))
  have ex (n : ℕ) : ∃ Z : Finset ℕ, N≤n →
      Z.card ≤ many n*(n+1) ∧ ¬available n Z := by
    by_cases l : N≤n
    · have a := (h n l).1
      push Not at a
      obtain ⟨Z,c,m⟩ := a
      exact ⟨Z,fun _ => ⟨c,m⟩⟩
    exact ⟨∅,fun t => (l t).elim⟩
  choose Z hz using ex
  let A := fun j n => N≤n ∧ InBlock j n
  let D : Book := fun j b => if t : ∃ n, A j n then
    if b=height t.choose then irregular t.choose else if b=lower t.choose then Z t.choose else ∅
    else ∅
  have small : ForestGateTrim.Small D := by
    apply Eventually.of_forall
    intro j b _ _
    unfold D
    split
    next t =>
      obtain ⟨l,u⟩ := t.choose_spec
      split
      next e => rw [e]; exact firstCost (h _ l).2 u
      split
      next e =>
        rw [e]
        exact (Nat.mul_le_mul_left _ (hz _ l).1).trans (secondCost (h _ l).2 u)
      simp
    simp
  obtain ⟨n,f,l⟩ := ((ForestGateFamily.forced small bad).and_eventually (eventually_ge_atTop N)).exists
  apply (hz n l).2
  apply obtainSet (h n l).2 f
  · intro j v
    have t : ∃ k, A j k := ⟨n,l,v⟩
    unfold D
    rw [dif_pos t,ForestGateUniversal.unique t.choose_spec.2 v,if_pos rfl]
  intro j v
  have t : ∃ k, A j k := ⟨n,l,v⟩
  unfold D
  rw [dif_pos t,ForestGateUniversal.unique t.choose_spec.2 v,
    if_neg (scale (h n l).2 v).2.1.ne,if_pos rfl]

def Dense (n R : ℕ) :=
  ∃ f : ℕ → Finset ℕ, (∀ i<R, f i⊆candidates n ∧ (f i).card=n+1 ∧ bundle n (f i) ∧
    ∀ z∈f i, ready n z) ∧ ∀ i<R, ∀ j<R, i≠j →
      Disjoint ((f i).image (dest n)) ((f j).image (dest n))
theorem pack {n : ℕ} (a : ∀ Z : Finset ℕ, Z.card≤many n*(n+1) → available n Z)
    (R : ℕ) (l : R≤many n) : Dense n R := by
  induction R with
  | zero => exact ⟨fun _ => ∅,by simp⟩
  | succ R ih =>
    obtain ⟨f,g,h⟩ := ih (by omega)
    let Z := (range R).biUnion fun i => (f i).image (dest n)
    have b : Z.card≤many n*(n+1) := by
      apply card_biUnion_le.trans
      apply (sum_le_card_nsmul _ _ (n+1) (fun i v =>
        card_image_le.trans (g i (mem_range.mp v)).2.1.le)).trans
      rw [smul_eq_mul,card_range]
      exact Nat.mul_le_mul_right _ (by omega)
    obtain ⟨T,s,c,q,r⟩ := a Z b
    have sep (i : ℕ) (u : i<R) : Disjoint (T.image (dest n)) ((f i).image (dest n)) := by
      apply disjoint_left.mpr
      intro z v w
      obtain ⟨x,x0,rfl⟩ := mem_image.mp v
      exact (r x x0).2 (mem_biUnion.mpr ⟨i,mem_range.mpr u,w⟩)
    refine ⟨fun i => if i=R then T else f i,?_,?_⟩
    · intro i hi
      dsimp only
      split
      · exact ⟨s,c,q,fun x v => (r x v).1⟩
      exact g i (by omega)
    intro i hi j hj ij
    dsimp only
    split <;> split
    · omega
    · exact sep _ (by omega)
    · exact (sep _ (by omega)).symm
    exact h _ (by omega) _ (by omega) ij

theorem forced (bad : ∃ x, 0<x ∧ ¬Converges x) :
    ∃ᶠ n in atTop, Dense n (many n) :=
  (universal bad).mono fun _ a => pack a _ le_rfl

theorem cross {n x y z v m t i j : ℕ} (a : 20≤n)
    (f : Landing (2^height n) x z m) (g : Landing (2^height n) y v t)
    (p : ready n z) (q : ready n v) (e : dest n z ≠ dest n v)
    (l : i≤m+extra n) (r : j≤t+extra n) : run x i≠run y j := by
  intro b
  exact e ((carry a f p l).symm.trans ((congrArg (dest n) b).trans (carry a g q r)))
#print axioms forced
#print axioms cross
end
end IslandPortGateDense
