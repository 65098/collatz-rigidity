-- Lean 4.30.0-rc2. Force many nonconstant displacement times on each of the two sides.
import GuardLinkMotionBall
import ForestSyncResult
namespace GuardLinkMotionMany
open Clock24 CrossScale ForestGateFamily GuardDualTable GuardPackShape
open GuardLinkMergeMotion GuardLinkMergeCode GuardLinkMotionBall GuardLinkFlowReal
open IslandPortRatioLotDual StripPoolSample Finset Classical
noncomputable section
variable {n : ℕ} {D : ℕ → Data n} {S W : Finset ℕ} {f : ℕ → Sample n} {t : Times n}

def Near (D E : Data n) (b : Bool) :=
  base n≤agree (tally D b) (raw E b) (base n)+height n/200
theorem symm {D E : Data n} {b : Bool} (s : Near D E b) : Near E D b := by
  unfold Near agree tally at *
  simpa only [eq_comm] using s

theorem inj (h : Bundle f S D) (s : W⊆S) (g : ∀ i∈W,∀ j∈W,Together (D i) (D j) t)
    (b : Bool) : Set.InjOn (fun i => raw (D i) b) W := by
  intro i I j J e
  have p := (h.2.1 i (s I)).2.1
  have q := (h.2.1 j (s J)).2.1
  have r := g i I j J
  have d := GuardLinkMergeMotion.same p q r 0
  have u : (D i).y%2^base n=(D j).y%2^base n := by
    change raw (D i) b=raw (D j) b at e
    unfold raw at e;omega
  have l : GuardLinkMergeShift.offset (D i)=GuardLinkMergeShift.offset (D j) := by
    have z : 2^GuardLinkMergeArm.cut n ∣ 2^base n := Nat.pow_dvd_pow 2 (by unfold GuardLinkMergeArm.cut base;omega)
    unfold GuardLinkMergeShift.offset
    rw [←Nat.mod_mod_of_dvd (D i).y z,u,Nat.mod_mod_of_dvd _ z]
  have v := GuardLinkMergeShift.displacement p q r 0 false
  have y : X (D i) 0=X (D j) 0 := by simp only [source,l,add_left_inj] at v;exact v
  have x := (p.2 0).2.2.1.1
  rw [y,(r.1 0).2.1,(q.2 0).2.2.1.1] at x
  by_contra ne
  have z := (h.2.2 i (s I) j (s J) ne 0 false 0 false).1.1
  change ¬StripFuzzySpan.Around ((D i).z 0) ((D j).z 0) _ at z
  rw [x] at z
  exact z ⟨Nat.le_add_right ..,Nat.le_add_right ..⟩

def Far (D E : Data n) := ∀ b, ¬Near D E b
def amount (n : ℕ) := 2^(6*height n/1000)
theorem many (a : 2^128≤n) (h : Bundle f S D) (s : W⊆S)
    (g : ∀ i∈W,∀ j∈W,Together (D i) (D j) t) (c : 2^(78*height n/1000)<W.card) :
    ∃ F : ℕ → ℕ,(∀ i<amount n,F i∈W) ∧
      ∀ i<amount n,∀ j<amount n,i≠j → Far (D (F i)) (D (F j)) := by
  let ball := fun i b => W.filter fun j => Near (D i) (D j) b
  have cost (i b) : (ball i b).card≤2^(71*height n/1000) := by
    apply few a _ (fun j => raw (D j) b) (tally (D i) b) ((inj h s g b).mono (show ↑(ball i b)⊆(W:Set ℕ) from fun _ m => (mem_filter.mp m).1))
    · intro j _
      have := Nat.mod_lt (D j).y (Nat.two_pow_pos (base n))
      have := Nat.two_pow_pos (base n)
      rw [pow_succ];unfold raw;split <;>omega
    exact fun _ m => (mem_filter.mp m).2
  let R := fun i j => Far (D i) (D j)
  have pick (U : Finset ℕ) (u : U.card≤amount n) :
      ∃ j,j∈W ∧ ({j}:Finset ℕ).card≤1 ∧ ∀ i∈U,∀ k∈({j}:Finset ℕ),R i k := by
    let A := U.biUnion fun i => ball i false ∪ ball i true
    have p : A.card≤2^(78*height n/1000) := by
      have v := (StripPoolRates.room a).1
      apply card_biUnion_le.trans
      apply (sum_le_sum fun i _ => (card_union_le ..).trans (Nat.add_le_add (cost i false) (cost i true))).trans
      rw [sum_const,smul_eq_mul,←two_mul,←pow_succ']
      apply (Nat.mul_le_mul_right _ u).trans
      rw [amount,←pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    obtain ⟨j,J,v⟩ := not_subset.mp (show ¬W⊆A from fun l => c.not_ge ((card_le_card l).trans p))
    refine ⟨j,J,by simp,?_⟩
    intro i I k K b e
    have := mem_singleton.mp K
    subst k
    apply v
    apply mem_biUnion.mpr
    refine ⟨i,I,?_⟩
    cases b
    · exact mem_union_left _ (mem_filter.mpr ⟨J,e⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨J,e⟩)
  obtain ⟨F,l,v⟩ := ForestPoolPack.pack (fun i => {i}) (fun i => i∈W) R
    (fun _ _ e b r => e b (symm r)) (amount n) 1 (amount n) (by simp) pick
  exact ⟨F,l,fun i I j J e => v i I j J e _ (mem_singleton_self _) _ (mem_singleton_self _)⟩
#print axioms many
end
end GuardLinkMotionMany
