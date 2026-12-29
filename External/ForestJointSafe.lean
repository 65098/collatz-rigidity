import ForestJointBand
import IslandPortRatioHiddenList
namespace ForestJointSafe
open ForestGateFamily ForestPoolPairs ForestHiddenBlock ForestHiddenPrefix
open StripPoolSample StripPoolPolicy StripPoolBlind IslandPortRatioHiddenList
open GuardLinkWordTight GuardLinkWordBand GuardLinkPoolPhase IslandPortRatioPoolWord
open GuardDualSlope StripPoolAfter StripNearTest IslandPortRatioPalette IslandPortRatioOrdered
open Finset Classical Filter GateTest
noncomputable section
variable {n : ℕ}

def Joint (f : ℕ → Sample n) (E Z W : Finset ℕ) (d : ℕ) :=
  ∃ r : ℕ → ℕ → ℕ, (∀ x∈W, RowsAt f x E (r x) ∧ ∀ i∈E,∀ j b,∀ z,
    (z∈Z ∧ z∈shell n ∨ ∃ k, k ≤ i ∧ z∈lot (f k)) →
    Strong n z (out (atRow (F f i) (r x i)) j b)) ∧
    ∀ i∈E,∀ k∈E,∀ x∈W,∀ y∈W,∀ j b,
      let P := F f i
      let Q := F f k
      let D := err P Q j b (r x i) (r x k)-err P Q j b (r y i) (r y k)
      (2:ℤ)^d*|D| < m P j b

theorem select (h : 2^128≤n) {f : ℕ → Sample n} {E Z T : Finset ℕ} {d R : ℕ}
    (p : ∀ i∈E, real (F f i)) (k : ∀ i∈E,∀ j∈E,key (F f i)=key (F f j))
    (ne : E.Nonempty) (s : ∀ x∈T, Safe f E Z x) (l : d+1≤cut n)
    (u : 2^((d+2)*E.card)*R<T.card) : ∃ W⊆T,R<W.card ∧ Joint f E Z W d := by
  unfold Safe at s
  choose! r t g using s
  obtain ⟨o,v⟩ := ne
  let A := fun i x => delta (F f i) (F f o) (r x i) (r x o)
  have bound : ∀ i∈E,∀ x∈T, |A i x|<(2:ℤ)^cut n := by
    intro i b x w
    exact window (((t x w).1 i b).2.1.trans ((t x w).1 o v).2.1.symm)
  obtain ⟨W,w,c,a0⟩ := ForestJointBand.thin E T A bound l u
  refine ⟨W,w,c,r,fun x e => ⟨t x (w e),g x (w e)⟩,?_⟩
  intro i b q e x X y Y j z
  have tx := t x (w X)
  have ty := t y (w Y)
  have U := line (p i b) (p q e) (k i b q e) (tx.1 i b).1 (ty.1 i b).1
    (tx.1 q e).1 (ty.1 q e).1 (tx.2 i b q e j z) (ty.2 i b q e j z)
  have eq (x) : delta (F f i) (F f q) (r x i) (r x q)=A i x-A q x := by
    unfold A delta;ring
  have AP : 0<(a (F f i) j z:ℤ) := by unfold a IslandPortRatioRelay.mult;split <;> positivity
  dsimp only
  rw [U,eq x,eq y,abs_mul,abs_of_pos AP,mul_left_comm]
  exact (mul_lt_mul_of_pos_left (a0 i b q e x X y Y) AP).trans_le (slope h (p i b) j z)

theorem forced (bad : ∃ x,0<x ∧ ¬Converges x) :
    ∃ᶠ n in atTop, ∀ pol : Policy n, Can pol →
      ∃ f : ℕ → Sample n, Ordered (count n) (Done pol) f ∧
      ∀ t≤20, 0<t → ∃ E⊆range (count n), E.card=t ∧
        (∀ i∈E,real (F f i)) ∧ (∀ i∈E,∀ j∈E,key (F f i)=key (F f j)) ∧
        ∀ Z : Finset ℕ, Z.card≤2^allowance n t →
        ∀ d R : ℕ, d+1≤cut n → (d+2)*t+R≤exponent n t-1 →
          ∃ W : Finset ℕ, 2^R<W.card ∧ Joint f E Z W d := by
  apply ((ForestHiddenBlock.forced bad).and_eventually (eventually_ge_atTop (2^128))).mono
  rintro n ⟨⟨_,p⟩,h⟩ pol hp
  obtain ⟨f,o,b⟩ := p pol hp
  refine ⟨f,o,?_⟩
  intro t l pos
  obtain ⟨E,e,c,u,k,Y,v,g⟩ := b t l
  have ne := card_pos.mp (pos.trans_eq c.symm)
  refine ⟨E,e,c,u,k,?_⟩
  intro Z z d R a q
  obtain ⟨T,_,w,s⟩ := survive h l o e ne g v z
  obtain ⟨W,_,m,j⟩ := select h u k ne s a (R:=2^R)
    (by rw [c,←pow_add]; exact (Nat.pow_le_pow_right (by decide) q).trans_lt w)
  exact ⟨W,m,j⟩
end

open Lean in
run_cmd do
  for (n, deps) in #[
      (`ForestJointSafe.select, #[`ForestJointBand.thin, `GuardLinkWordBand.window,
        `GuardLinkWordTight.line, `GuardLinkWordTight.slope]),
      (`ForestJointSafe.forced, #[`ForestHiddenBlock.forced,
        `IslandPortRatioHiddenList.survive, `ForestJointSafe.select])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestJointSafe
