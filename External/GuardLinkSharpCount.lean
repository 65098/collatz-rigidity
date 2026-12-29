-- Lean 4.30.0-rc2. Global accounting for adaptive representatives and corrupted parity lists.
import GuardLinkSharpGroups
namespace GuardLinkSharpCount
open GuardLinkSharpSelect GuardLinkSharpGroups
open ForestGateFamily GuardDualTable GuardDualSlope IslandPortRatioFutureCode
open Finset Classical IslandPortRatioDirectPack IslandPortRatioGroupLayer IslandPortRatioGroupTrim
open CrossScale Clock24 IslandPortRatioFutureAvoid Filter GateTest IslandPortRatioGroupJoint
open GuardLinkSharpBall
noncomputable section
variable {n : ℕ} {D : ℕ → Data n} {V : Finset ℕ} {F : ℕ → Key n}

def lower (n : ℕ) := 2^(7909*height n/10000+8*height n/1000000)
def RowSet (D : ℕ → Data n) (R : Finset ℕ) :=
  ∀ i∈R,∀ j∈R,i≠j → ∀ l b k c,∀ t≤height n,∀ u≤height n,
    run (out (D i) l b) t=run (out (D j) k c) u →
      (start n<t ∨ start n<u) ∧
      GuardLinkSharpBall.gap n<(Diff n (out (D i) l b) (out (D j) k c)).card

theorem combine (h : Batch D V F) : ∃ R⊆V,lower n<R.card ∧ RowSet D R := by
  obtain ⟨S,d,f,g,v⟩ := h
  choose! U sub big sep far using fun i (I : i∈S) => (g i I).2
  have m (i) (I : i∈S) (x) (X : x∈U i) := IslandPortRatioGroupTrim.mem.mp (sub i I X)
  have dis : Set.PairwiseDisjoint (S:Set ℕ) U := by
    intro i I j J e
    exact disjoint_left.mpr fun x X Y => (v i I j J e).1 ((m i I x X).2.symm.trans (m j J x Y).2)
  refine ⟨S.biUnion U,?_,?_,?_⟩
  · intro x X
    obtain ⟨i,I,t⟩ := mem_biUnion.mp X
    exact (m i I x t).1
  · rw [card_biUnion dis,lower,pow_add]
    apply (Nat.mul_lt_mul_of_pos_right d (Nat.two_pow_pos _)).trans_le
    rw [←smul_eq_mul,←sum_const]
    exact sum_le_sum fun i I => (big i I).le
  intro x X y Y e l b k c t T u B eq
  obtain ⟨i,I,a⟩ := mem_biUnion.mp X
  obtain ⟨j,J,r⟩ := mem_biUnion.mp Y
  by_cases z : i=j
  · subst j
    refine ⟨?_,far i I x a y r e l b k c⟩
    by_contra! w
    exact sep i I x a y r e l b k c t u (by unfold start at w;omega) (by unfold start at w;omega) eq
  exact False.elim ((v i I j J z).2 _ (sub i I a) _ (sub j J r) l b k c t T u B eq)

def miss (n x : ℕ) (P : ℕ → ℕ) := (range (len n)).filter fun i => run x (start n+i)%2≠P i
theorem triangle (n x y : ℕ) (P : ℕ → ℕ) :
    (Diff n x y).card≤(miss n x P).card+(miss n y P).card := by
  apply le_trans _ (card_union_le ..)
  apply card_le_card
  intro i I
  obtain ⟨t,e⟩ := mem_filter.mp I
  by_cases b : run x (start n+i)%2=P i
  · exact mem_union_right _ (mem_filter.mpr ⟨t,fun q => e (b.trans q.symm)⟩)
  exact mem_union_left _ (mem_filter.mpr ⟨t,b⟩)

theorem charge {R : Finset ℕ} (p : RowSet D R) {α : Type} (Y : ℕ → α)
    (Z : α → ℕ) (P : α → ℕ → ℕ)
    (cover : ∀ i∈R,∃ l b,∃ t≤height n,run (out (D i) l b) t=Z (Y i) ∧
      (t≤start n ∨ 2*(miss n (out (D i) l b) (P (Y i))).card≤GuardLinkSharpBall.gap n))
    (same : ∀ i∈R,∀ j∈R,Y i=Y j → ∀ l b,∀ t≤height n,run (out (D i) l b) t=Z (Y i) →
      start n<t → ∀ k c,∀ u≤height n,run (out (D j) k c) u=Z (Y j) → start n<u) :
    R.card=(R.image Y).card := by
  symm
  apply card_image_of_injOn
  intro i I j J e
  by_contra ne
  obtain ⟨l,b,t,T,q,v⟩ := cover i I
  obtain ⟨k,c,u,B,r,w⟩ := cover j J
  obtain ⟨g,h⟩ := p i I j J ne l b k c t T u B (q.trans ((congrArg Z e).trans r.symm))
  have A : start n<t ∧ start n<u := g.elim
    (fun f => ⟨f,same i I j J e l b t T q f k c u B r⟩)
    (fun f => ⟨same j J i I e.symm k c u B r f l b t T q,f⟩)
  have L := triangle n (out (D i) l b) (out (D j) k c) (P (Y j))
  rw [e] at v
  omega
#print axioms combine
#print axioms charge
end
end GuardLinkSharpCount
