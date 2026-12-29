-- Lean 4.30.0-rc2. Greedy packing shared across all gates.
import IslandPortRatioRelayResult
namespace IslandPortRatioRelayOrder
open ForestGateFamily Finset Classical FloorVisits StripPreSpan StripNearTest CrossScale Clock24
open IslandPortRatioRelayChain IslandPortRatioDirectPack IslandPortRatioRelayDrop
open IslandPortRatioGroupPrice IslandPortRatioRelayDensity IslandPortRatioRelayTop
open IslandPortRatioRelayMask GuardDualTable GuardLinkFlowReal IslandPortRatioRelayAvoid
noncomputable section
variable {n b z : ℕ} {D : ℕ → Data n} {V : Finset ℕ}
open IslandPortRatioRelayRead
open IslandPortRatioRelayMatch IslandPortRatioGroupJoint IslandPortRatioGroupLayer
open IslandPortRatioFutureCode IslandPortRatioGroupCount Filter GateTest
variable {F : ℕ → Key n}

open IslandPortRatioRelayResult
local notation "amt" => IslandPortRatioRelayMatch.many
local notation "hi" => IslandPortRatioRelayTop.top
def AtGate (n b i : ℕ) := 5*stop n≤b ∧ b≤hi n ∧ i<amt n b
def Sep (b : ℕ) (P Q : Data n) :=
  ∀ j c j' c', mark b P j c≠mark b Q j' c'
theorem extend (s : Spread D V) (m : ℕ) :
    ∃ f : ℕ → ℕ,∀ i<m,(∃ b,AtGate n b i) →
      f i∈V ∧ ∃ b,AtGate n b i ∧ (∀ d,AtGate n d i → b≤d) ∧
        ∀ k < i,Sep b (D (f k)) (D (f i)) := by
  induction m with
  | zero => exact ⟨id,by simp⟩
  | succ m ih =>
    obtain ⟨f,H⟩ := ih
    by_cases e : ∃ b,AtGate n b m
    · let b := Nat.find e
      obtain ⟨g,l,q⟩ := Nat.find_spec e
      have p : stop n≤b := by unfold b;omega
      have pick (U : Finset ℕ) (u : U.card≤2^b/loss n) :
          ∃ i,i∈V ∧ (marks b (D i)).card≤(n+1)*2 ∧ ∀ y∈U,∀ z∈marks b (D i), y≠z := by
        by_cases h : ∀ i∈V,∃ j c,mark b (D i) j c∈U
        · choose! j c H using h
          have v := (s (fun i => out (D i) (j i) (c i)) (fun i _ => ⟨_,_,rfl⟩)).2 b p l
          refine False.elim (v.not_ge ((Nat.mul_le_mul_right _ ((card_le_card ?_).trans u)).trans ?_))
          · intro x X; obtain ⟨i,I,rfl⟩ := mem_image.mp X;exact H i I
          rw [mul_comm];exact Nat.mul_div_le .. 
        push Not at h
        obtain ⟨i,I,e⟩ := h
        refine ⟨i,I,card_image_le.trans (by simp),?_⟩
        intro y Y z Z eq
        obtain ⟨⟨j,c⟩,_,rfl⟩ := mem_image.mp Z
        exact e j c (eq ▸ Y)
      let U := (range m).biUnion fun k => marks b (D (f k))
      have u : U.card≤2^b/loss n := by
        apply card_biUnion_le.trans
        apply (sum_le_card_nsmul _ _ ((n+1)*2) (fun i _ => card_image_le.trans (by simp))).trans
        rw [smul_eq_mul,card_range]
        exact (Nat.mul_le_mul_right _ q.le).trans (by unfold IslandPortRatioRelayMatch.many;rw [mul_comm];exact Nat.mul_div_le ..)
      obtain ⟨x,X,_,A⟩ := pick U u
      refine ⟨fun i => if i=m then x else f i,?_⟩
      intro i I E
      by_cases v : i=m
      · subst i
        simp only [if_pos rfl]
        refine ⟨X,b,Nat.find_spec e,fun d h => Nat.find_min' e h,?_⟩
        intro k K j c j' c'
        rw [if_neg K.ne]
        exact A _ (mem_biUnion.mpr ⟨k,mem_range.mpr K,mem_image.mpr ⟨(j,c),mem_univ _,rfl⟩⟩)
          _ (mem_image.mpr ⟨(j',c'),mem_univ _,rfl⟩)
      obtain ⟨t,d,u',w,y⟩ := H i (by omega) E
      simp only [if_neg v]
      refine ⟨t,d,u',w,?_⟩
      intro k K;rw [if_neg (by omega : k≠m)];exact y k K
    refine ⟨f,?_⟩
    intro i I E
    have ne : i≠m := fun h => e (h ▸ E)
    exact H i (by omega) E
#print axioms extend
end
end IslandPortRatioRelayOrder
