-- Lean 4.30.0-rc2. Transfer early motion to the deeper FutureJoint clocks.
import GuardLinkLastResult
namespace GuardLinkLastEarly
open ForestGateFamily Finset Classical GuardDualTable GuardDualSlope GuardPackShape
open IslandPortRatioDirectPack IslandPortRatioFutureAvoid Clock24 CrossScale
open IslandPortRatioFutureArm IslandPortRatioFutureCode GuardLinkMergeMotion
open GuardLinkMotionMany GuardLinkMotionBall
noncomputable section
variable {n : ℕ} {D : ℕ → Data n} {t : Times n} {V : Finset ℕ}

theorem digits {D E : Data n} (p : Ok D) (q : Ok E) (h : Together D E t) (j : Fin (n+1)) :
    digit D j=digit E j := by
  have v := project p j
  rw [h.2.1,(h.1 j).1,←project q j] at v
  have e : base n=IslandPortRatioFutureArm.cut n+(base n-IslandPortRatioFutureArm.cut n) := by
    unfold base IslandPortRatioFutureArm.cut;omega
  unfold digit
  rw [e,pow_add,←Nat.div_div_eq_div_mul,←Nat.div_div_eq_div_mul,v]

theorem inj (p : Pool D) (s : V⊆range (sizeN n)) (g : ∀ i∈V,∀ j∈V,Together (D i) (D j) t)
    (b : Bool) : Set.InjOn (fun i => raw (D i) b) V := by
  intro i I j J e
  have r := (p.1 i (mem_range.mp (s I))).1
  have q := (p.1 j (mem_range.mp (s J))).1
  have d := digits r q (g i I j J) 0
  have w (H : Data n) (h : Ok H) : X H 0=H.y%2^base n+2^base n*digit H 0 := by
    have u : X H 0%2^base n=H.y%2^base n :=
      Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by have := (h.2 0).1.1;unfold base;omega))
    rw [←u,digit,Nat.mod_add_div]
  have v : (D i).y%2^base n=(D j).y%2^base n := by
    change raw (D i) b=raw (D j) b at e
    unfold raw at e;omega
  have y : X (D i) 0=X (D j) 0 := by rw [w _ r,w _ q,d,v]
  have x := (r.2 0).2.2.1.1
  rw [y,((g i I j J).1 0).2.1,(q.2 0).2.2.1.1] at x
  by_contra ne
  have z := p.2 i (mem_range.mp (s I)) j (mem_range.mp (s J)) ne 0 false 0 false
  change ¬StripFuzzySpan.Around ((D i).z 0) ((D j).z 0) _ at z
  rw [x] at z
  exact z ⟨Nat.le_add_right ..,Nat.le_add_right ..⟩

theorem few (a : 2^128≤n) (p : Pool D) (s : V⊆range (sizeN n))
    (g : ∀ i∈V,∀ j∈V,Together (D i) (D j) t) (i : ℕ) (b : Bool) :
    (V.filter fun j => GuardLinkMotionMany.Near (D i) (D j) b).card≤2^(71*height n/1000) := by
  apply GuardLinkMotionBall.few a _ (fun j => raw (D j) b) (tally (D i) b)
    ((inj p s g b).mono (fun _ m => (mem_filter.mp m).1))
  · intro j _
    have := Nat.mod_lt (D j).y (Nat.two_pow_pos (base n))
    have := Nat.two_pow_pos (base n)
    rw [pow_succ];unfold raw;split <;>omega
  exact fun _ m => (mem_filter.mp m).2

def Moving (D E : Data n) (b : Bool) :=
  ∃ L⊆range (base n),height n/200<L.card ∧ ∀ r∈L,∀ j k,E.h j<E.h k →
    node E k b (r+1)+node D j b (r+1)≠node D k b (r+1)+node E j b (r+1)

theorem moving {D E : Data n} (a : 2^128≤n) (p : Ok D) (q : Ok E) (h : Together D E t)
    (b : Bool) (v : ¬GuardLinkMotionMany.Near D E b) : Moving D E b := by
  let A := (range (base n)).filter fun r => tally E b (r+1)=tally D b (r+1)
  have small : A.card+height n/200<base n := lt_of_not_ge v
  refine ⟨range (base n) \ A,sdiff_subset,?_,?_⟩
  · rw [card_sdiff_of_subset (show A⊆range (base n) from filter_subset ..),card_range];omega
  intro r R j k U e
  obtain ⟨l,x⟩ := mem_sdiff.mp R
  have u : r+1≤base n := mem_range.mp l
  apply x
  refine mem_filter.mpr ⟨l,?_⟩
  rw [(push p u j b).2,(push p u k b).2,(push q u j b).2,(push q u k b).2,
    digits p q h j,digits p q h k] at e
  have w := Nat.mul_lt_mul_of_pos_left (GuardLinkMergeContrast.ascending a q U) (Nat.two_pow_pos (base n-(r+1)))
  apply Nat.pow_right_injective (by decide : 1<3)
  rcases lt_trichotomy (3^tally D b (r+1)) (3^tally E b (r+1)) with y|y|y
  · nlinarith only [e,y,w]
  · exact y.symm
  nlinarith only [e,y,w]
#print axioms moving
#print axioms few
end
end GuardLinkLastEarly
