import ForestGateFamily
import ForestGateCapacity

namespace ForestGateUniversal
open ForestGateFamily ForestGateKept FloorVisits IslandPortDigitGate GateTest CrossScale
open Filter Finset Classical

def Wide (n : ℕ) (Z : Finset ℕ) : Prop :=
  ∃ (y : ℕ) (T : Finset ℕ), n<T.card ∧
    (∀ j∈T, (n+1)^6+1≤j ∧ j≤(n+2)^6 ∧ prefixAt y j∈pool j ∧
      ∃ m z, Landing (2^height n) (prefixAt y j) z m ∧ 0<m ∧ m≤6*j ∧
        z∉Z) ∧
    (∀ j∈T, ∀ k∈T, ∀ i t, run (prefixAt y j) i ≠ run ((prefixAt y k) + 1) t) ∧
    ∀ j∈T, ∀ k∈T, k<j → ∀ m t z v,
      Landing (2^height n) (prefixAt y j) z m →
      Landing (2^height n) (prefixAt y k) v t →
      ∀ i≤m+extra n, ∀ r≤t+extra n, run (prefixAt y j) i ≠ run (prefixAt y k) r

def InBlock (j n : ℕ) := (n+1)^6+1≤j ∧ j≤(n+2)^6

theorem unique {j n m : ℕ} (p : InBlock j n) (q : InBlock j m) : n=m := by
  have aux {a b : ℕ} (h : InBlock j a) (g : InBlock j b) (r : a<b) : False := by
    have u := Nat.pow_le_pow_left (show a+2≤b+1 by omega) 6
    exact (Nat.not_succ_le_self _) (g.1.trans (h.2.trans u))
  exact le_antisymm (le_of_not_gt (aux q p)) (le_of_not_gt (aux p q))

theorem forcedAux (cap : ∀ᶠ n : ℕ in atTop, ∀ j : ℕ, (n+1)^6+1≤j → j≤(n+2)^6 →
    (j+1)^4*2^((n+1)^6/20)≤2^(StripGateClock.span j (height n)))
    (bad : ∃ x, 0<x ∧ ¬Converges x) :
    ∃ᶠ n in atTop, ∀ Z : Finset ℕ, Z.card ≤ 2^((n+1)^6/20) → Wide n Z := by
  by_contra fail
  obtain ⟨N,r⟩ := eventually_atTop.mp ((not_frequently.mp fail).and cap)
  have ex (n : ℕ) : ∃ Z : Finset ℕ, N≤n →
      Z.card ≤ 2^((n+1)^6/20) ∧ ¬Wide n Z := by
    by_cases l : N≤n
    · have a := (r n l).1
      push Not at a
      obtain ⟨Z,c,m⟩ := a
      exact ⟨Z,fun _ => ⟨c,m⟩⟩
    exact ⟨∅,fun t => (l t).elim⟩
  choose Z hz using ex
  let A (j b n : ℕ) := N≤n ∧ InBlock j n ∧ b=height n
  let D : Book := fun j b => if h : ∃ n, A j b n then Z h.choose else ∅
  have small : ForestGateTrim.Small D := by
    apply Eventually.of_forall
    intro j b _ _
    unfold D
    split
    next h =>
      obtain ⟨l,t,e⟩ := h.choose_spec
      conv_rhs => rw [e]
      exact (Nat.mul_le_mul_left _ (hz _ l).1).trans ((r _ l).2 j t.1 t.2)
    simp
  obtain ⟨n,⟨y,T,c,p,q,v⟩,l⟩ :=
    ((ForestGateFamily.forced small bad).and_eventually (eventually_ge_atTop N)).exists
  apply (hz n l).2
  refine ⟨y,T,c,?_,q,v⟩
  intro j a
  obtain ⟨u,w,g,m,z,f,o,t,s⟩ := p j a
  refine ⟨u,w,ForestGateKept.sub D j g,m,z,f,o,t,?_⟩
  have h : ∃ i, A j (height n) i := ⟨n,l,⟨u,w⟩,rfl⟩
  unfold D at s
  rw [dif_pos h,unique h.choose_spec.2.1 (show InBlock j n from ⟨u,w⟩)] at s
  exact s

theorem forced (bad : ∃ x, 0<x ∧ ¬Converges x) :
    ∃ᶠ n in atTop, ∀ Z : Finset ℕ, Z.card ≤ 2^((n+1)^6/20) → Wide n Z :=
  forcedAux ForestGateCapacity.bound bad

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestGateUniversal.unique, #[`ForestGateUniversal.InBlock]),
      (`ForestGateUniversal.forcedAux, #[`ForestGateFamily.forced, `ForestGateKept.sub,
        `ForestGateUniversal.unique]),
      (`ForestGateUniversal.forced, #[`ForestGateUniversal.forcedAux, `ForestGateCapacity.bound])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end ForestGateUniversal
