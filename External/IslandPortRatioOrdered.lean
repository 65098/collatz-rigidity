-- Lean 4.30.0-rc2. One-way upgrade of StripPoolBeyond.pack, at the original price.
import StripPoolBeyond
namespace IslandPortRatioOrdered
open GuardDualTable GuardLinkFan ForestGateFamily Finset Classical GateTest Filter
open StripPoolFork StripPoolTrace StripPoolSample StripPoolCharge StripPoolChoice
open StripPoolPacking StripPoolAfter StripNearTest
noncomputable section
variable {n : ℕ}
def Universe (Q : FanData n) := Q.R.biUnion fun v => (Q.D v).S.biUnion fun i => trace ((Q.D v).D i)
theorem small {P : Sample n} (p : Valid P) : lot P⊆Universe P.1 := by
  intro y m
  obtain ⟨e,t,b⟩ := mem_biUnion.mp m
  obtain ⟨x,z⟩ := p.2 e t
  exact mem_biUnion.mpr ⟨_,x,mem_biUnion.mpr ⟨_,z,b⟩⟩

def Ordered (m : ℕ) (kind : Sample n → Prop) (f : ℕ → Sample n) :=
  (∀ i<m, Valid (f i) ∧ kind (f i)) ∧
  ∀ j<m,∀ i<j,∀ y∈lot (f i),∀ z∈Universe (f j).1,Strong n y z

theorem rich {m : ℕ} {kind : Sample n → Prop} {f : ℕ → Sample n} (p : Ordered m kind f) :
    ∀ i<m, ∀ j<m, i≠j → ∀ y∈lot (f i), ∀ z∈lot (f j), Strong n y z := by
  intro i t j u e y r z l
  rcases lt_or_gt_of_ne e with a|a
  · exact p.2 j u i a y r z (small (p.1 j u).1 l)
  exact StripPoolAfter.symm (p.2 i t j a z l y (small (p.1 i t).1 r))

theorem pack (a : 2^128≤n) (kind : Sample n → Prop) {m b : ℕ}
    (c : m*(b*fee n)*factor n≤room n/2)
    (pick : ∀ U : Finset ℕ,U.card≤room n/2 → ∃ P : Sample n, Valid P ∧ kind P ∧
      P.2.card≤b ∧ U⊆P.1.U) :
    ∃ f : ℕ → Sample n, Ordered m kind f ∧ ∀ i<m, (lot (f i)).card≤b*fee n := by
  induction m with
  | zero =>
    obtain ⟨p,_⟩ := pick ∅ (by simp)
    exact ⟨fun _ => p,by simp [Ordered],by simp⟩
  | succ m ih =>
    have r := (Nat.mul_le_mul_right (factor n)
      (Nat.mul_le_mul_right (b*fee n) (Nat.le_succ m))).trans c
    obtain ⟨f,⟨p,d⟩,s⟩ := ih r
    let U := (range m).biUnion fun i => lot (f i)
    have k : U.card≤m*(b*fee n) := by
      apply card_biUnion_le.trans
      apply (sum_le_card_nsmul _ _ _ (fun i t => s i (mem_range.mp t))).trans
      rw [smul_eq_mul,card_range]
    obtain ⟨P,v,g,l,t⟩ := pick (extra n U)
      ((StripPoolAfter.size n U).trans ((Nat.mul_le_mul_right _ k).trans r))
    refine ⟨fun i => if i=m then P else f i,⟨?_,?_⟩,?_⟩
    · intro i e
      dsimp only
      split
      · exact ⟨v,g⟩
      exact p i (by omega)
    · intro j e i u
      dsimp only
      rw [if_neg (show i≠m by omega)]
      split
      · intro y o z h
        have b0 : y∈U := mem_biUnion.mpr ⟨i,mem_range.mpr (by omega),o⟩
        obtain ⟨w,w0,h0⟩ := mem_biUnion.mp h
        obtain ⟨x,x0,h1⟩ := mem_biUnion.mp h0
        have r0 : Valid (P.1,{(w,x)}) := by
          refine ⟨v.1,?_⟩
          intro e f0
          rw [mem_singleton.mp f0];exact ⟨w0,x0⟩
        have r1 : z∈lot (P.1,{(w,x)}) := mem_biUnion.mpr ⟨(w,x),mem_singleton_self _,h1⟩
        obtain ⟨A,B⟩ := facts r0 (mem_singleton_self _)
        apply lift (StripPreSpan.size a (A.2 0).1).1 U b0 (inside a (p i (by omega)).1 o) (inside a r0 r1)
        intro y0 d0 s0
        exact (StripPoolTrace.far a A B v.1.1 (t d0) s0 h1).2
      exact d j (by omega) i u
    intro i e
    dsimp only
    split
    · exact StripPoolSample.size l
    exact s i (by omega)
#print axioms pack
#print axioms rich
end
end IslandPortRatioOrdered
