-- Lean 4.30.0-rc2. Preserve Broad and Twin rates with the entire future universe.
import IslandPortRatioOrdered
namespace IslandPortRatioLot
open IslandPortRatioOrdered StripPoolBeyond
open GuardDualTable GuardLinkFan ForestGateFamily Finset Classical GateTest Filter
open StripPoolFork StripPoolTrace StripPoolSample StripPoolCharge StripPoolChoice
open StripPoolPacking StripPoolAfter StripNearTest
noncomputable section
variable {n : ℕ}
theorem split (h : Ready n) :
    (∃ f, Ordered (countA n) (Broad (n:=n)) f ∧ ∀ i<countA n,(lot (f i)).card≤costA n*fee n) ∨
    (∃ f, Ordered (countB n) (Twin (n:=n)) f ∧ ∀ i<countB n,(lot (f i)).card≤costB n*fee n) := by
  have p := StripPoolBeyond.prices h.1
  by_cases q : ∀ U : Finset ℕ,U.card≤room n/2 →
      ∃ Q : FanData n, Good Q ∧ ¬Large Q ∧ U⊆Q.U
  · right
    apply IslandPortRatioOrdered.pack h.1 _ p.2
    intro U u
    obtain ⟨Q,g,b,l⟩ := q U u
    obtain ⟨I,r,k,c⟩ := twin g b
    exact ⟨(Q,I),⟨g,r⟩,k,c,l⟩
  left
  push Not at q
  obtain ⟨U,u,d⟩ := q
  apply IslandPortRatioOrdered.pack h.1 _ p.1
  intro V v
  obtain ⟨F,j,r,k,L,R,z,D,g⟩ := h.2 (U∪V)
  let Q : FanData n := ⟨U∪V,F,j,r,k,L,R,z,D⟩
  have c : (U∪V).card≤room n := (card_union_le ..).trans (by omega)
  have b : Good Q := ⟨c,g⟩
  have m : Large Q := of_not_not fun t => d Q b t subset_union_left
  obtain ⟨I,o,f,y⟩ := broad m
  exact ⟨(Q,I),⟨b,o⟩,f,y,subset_union_right⟩

theorem forced (bad : ∃ x,0<x ∧ ¬Converges x) :
    ∃ᶠ n in atTop, (∃ f, Ordered (countA n) (Broad (n:=n)) f ∧ ∀ i<countA n,(lot (f i)).card≤costA n*fee n) ∨
    (∃ f, Ordered (countB n) (Twin (n:=n)) f ∧ ∀ i<countB n,(lot (f i)).card≤costB n*fee n) :=
  (StripPoolFork.forced bad).mono (fun _ h => split h)



open CrossScale FloorVisits GuardDualSlope
theorem endTrace {F : Data n} (a : 2^128≤n) (u : Ok F) (j : Fin (n+1)) (b : Bool) :
    out F j b∈trace F := by
  have r (c t y : ℕ) (e : c≤1) (l : Landing (2^height n) (X F j+c) y t) : y∈trace F := by
    have m := member a u j e l.2.2
    rw [l.1] at m
    have h := (stay a u j e l.2.2).2
    rw [l.1] at h
    rw [snap,dif_neg (not_lt_of_ge l.2.1),max_eq_right h] at m
    exact m
  cases b
  · exact r 0 _ _ (by decide) (u.2 j).2.2.1
  exact r 1 _ _ (by decide) (u.2 j).2.2.2.1

theorem selected {P : Sample n} (a : 2^128≤n) (p : Valid P) {e} (u : e∈P.2)
    (j : Fin (n+1)) (b : Bool) :
    out ((P.1.D e.1).D e.2) j b∈lot P :=
  mem_biUnion.mpr ⟨e,u,endTrace a (facts p u).1 j b⟩
theorem allRows {P : Sample n} (a : 2^128≤n) (p : Valid P) {v x}
    (t : v∈P.1.R) (e : x∈(P.1.D v).S) (j : Fin (n+1)) (b : Bool) :
    out ((P.1.D v).D x) j b∈Universe P.1 :=
  mem_biUnion.mpr ⟨v,t,mem_biUnion.mpr ⟨x,e,endTrace a
    (GuardLinkSuffix.labels (p.1.2.2.2.2.2.2.2.1 v t) e).1 j b⟩⟩

theorem excluded {m : ℕ} {f : ℕ → Sample n} {kind : Sample n → Prop} (h : Ordered m kind f)
    {i j y : ℕ} (l : j<m) (q : i<j) (p : y∈Universe (f j).1) : y∉lot (f i) := by
  intro e
  exact (h.2 j l i q y e y p).1 ⟨Nat.le_add_right ..,Nat.le_add_right ..⟩
#print axioms forced
#print axioms selected
#print axioms excluded
end
end IslandPortRatioLot
