import ForestFiberCore
import ForestFiberRoom
import ForestLotDescent
namespace ForestLotMerge
open ForestGateFamily IslandPortRatioLotDual StripPoolSample GuardDualTable
open Clock24 CrossScale Finset Classical ForestLotShare StripPoolPolicy
open ForestLotDescent StripPoolShieldHistory StripPoolOnline IslandPortRatioLotShield Filter GateTest
noncomputable section
variable {n : ℕ} {f : ℕ → Sample n} {S : Finset ℕ} {D : ℕ → Data n}

abbrev Coord (n : ℕ) := Fin (n+1) × Bool
def start (D : ℕ → Data n) (j : Coord n) (i : ℕ) := GuardDualSlope.out (D i) j.1 j.2

def Merge (S : Finset ℕ) (D : ℕ → Data n) :=
  ∃ U⊆S,2^(988*height n/1000)<U.card ∧ ∀ j : Coord n,∀ i∈U,
    ∃ t≤height n,run (start D j i) t≤2^(91*height n/100) ∧
      2^(78*height n/1000)<(U.filter fun k =>
        run (start D j k) t=run (start D j i) t ∧
        odds (start D j k) t=odds (start D j i) t).card

theorem unpack {A x y i j : ℕ} (b : x<A) (c : y<A)
    (e : x+A*i=y+A*j) : x=y ∧ i=j := by
  rcases lt_trichotomy i j with l|l|l
  · have := Nat.mul_le_mul_left A (show i+1≤j from l)
    rw [Nat.mul_add,mul_one] at this;omega
  · subst j;omega
  have := Nat.mul_le_mul_left A (show j+1 ≤ i from l)
  rw [Nat.mul_add,mul_one] at this;omega

theorem merge (a : 2^128≤n) (h : Bundle f S D) : Merge S D := by
  obtain ⟨V,s,l,g⟩ := rows a h
  have low (j : Coord n) (i) (I : i∈V) : ∃ t≤height n,
      run (start D j i) t≤2^(91*height n/100) := g i I j.1 j.2
  choose! T time small using low
  let A := height n+1
  let R := fun j i => run (start D j i) (T j i)
  let Q := fun j i => odds (start D j i) (T j i)
  let Y := fun j i => T j i+A*(Q j i+A*R j i)
  have lt (j) (i) (I : i∈V) : T j i<A := Nat.lt_succ_of_le (time j i I)
  have qt (j) (i) (I : i∈V) : Q j i<A := (ForestGateFiber.oddCount ..).trans_lt (lt j i I)
  have box (j) (i) (I : i∈V) : Y j i≤A^2*(2^(91*height n/100)+1) := by
    have r : R j i≤2^(91*height n/100) := small j i I
    have q : Q j i+A*R j i < A*(2^(91*height n/100)+1) := by
      rw [mul_add,mul_one]
      have := Nat.mul_le_mul_left A r
      have := qt j i I
      omega
    have := Nat.mul_le_mul_left A (show Q j i+A*R j i+1≤_ from q)
    rw [mul_add A _ 1,mul_one,←mul_assoc,←pow_two] at this
    unfold Y
    have := lt j i I
    omega
  have budget := ForestFiberRoom.room a V (h.1.symm.trans_le l)
  obtain ⟨U,u,p,c⟩ := ForestFiberCore.core (r:=2^(988*height n/1000)) V Y _ (2^(78*height n/1000)) box
    (by simpa [A,Coord] using budget)
  refine ⟨U,u.trans s,p,?_⟩
  intro j i I
  refine ⟨T j i,time j i (u I),small j i (u I),(c j i I).trans_le (card_le_card ?_)⟩
  intro k K
  obtain ⟨v,e⟩ := mem_filter.mp K
  obtain ⟨t,b⟩ := unpack (lt j k (u v)) (lt j i (u I)) e
  obtain ⟨q,r⟩ := unpack (qt j k (u v)) (qt j i (u I)) b
  unfold Q at q
  unfold R at r
  rw [t] at q r
  exact mem_filter.mpr ⟨v,r,q⟩

theorem forced (bad : ∃ x,0<x ∧ ¬Converges x) :
    ∃ᶠ n in atTop,2^128≤n ∧ ∃ f,History (count n) f ∧ Chose (rule n) f (count n) ∧
      ∃ S D,Bundle f S D ∧ Diffuse S D ∧ Merge S D := by
  apply (ForestLotShare.forced bad).mono
  rintro n ⟨a,f,o,h,S,D,t,_,w⟩
  exact ⟨a,f,o,h,S,D,t,w,merge a t⟩
end

open Lean in
run_cmd do
  for (n, deps) in #[
      (`ForestLotMerge.unpack, #[`Nat.mul_le_mul_left]),
      (`ForestLotMerge.merge, #[`ForestLotMerge.unpack, `ForestLotDescent.rows,
        `ForestFiberCore.core, `ForestFiberRoom.room, `ForestGateFiber.oddCount]),
      (`ForestLotMerge.forced, #[`ForestLotMerge.merge, `ForestLotShare.forced])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestLotMerge
