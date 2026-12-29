import ForestSlotSelect
import ForestSlotMod
import ForestSlotBound

namespace ForestSlotPack
open ForestGateFamily Clock24 CrossScale Finset ForestOddTight FloorVisits

def Pack (n u : ℕ) (S : Finset ℕ) (x y : ℕ→ℕ) :=
  ∃ C⊆S,2^(gate n-89*height n/1000000)<C.card ∧ ∃ t<u, u≤t+height n/50 ∧
    ∃ m,C.card ≤ (u-t-1).choose m*(2^gate n/3^(m+1)+1) ∧
      ∀ b∈C,run (x b) t=run (y b) t ∧ (∀ d<t,run (x b) d≠run (y b) d) ∧
        odds (run (x b) t) (u-t)=m ∧ run (x b) t%3=2

theorem pack {n u : ℕ} {S : Finset ℕ} (h : 2^128≤n) (U : u≤5*height n)
    (B : 2^(gate n-88*height n/1000000)<S.card) (x y : ℕ→ℕ)
    (L : ∀ b∈S,Landing (2^gate n) (x b) b u)
    (F : ∀ b∈S,∃ t<u,run (x b) t=run (y b) t ∧ ∀ d<t,run (x b) d≠run (y b) d)
    (G : ∀ b∈S,∀ t≤u,run (x b) t=run (y b) t → 2≤t ∧ u≤t+height n/50) :
    Pack n u S x y := by
  obtain ⟨C,s,big,t,T,m,M⟩ := ForestSlotSelect.select h U B x y F
  obtain ⟨w,W⟩ := card_pos.mp ((Nat.two_pow_pos _).trans big)
  have mod3 (b) (I:b∈C) := ForestSlotMod.fork (M b I).1 (M b I).2.1
    (G b (s I) t T.le (M b I).1).1
  refine ⟨C,s,big,t,T,(G w (s W) t T.le (M w W).1).2,m,?_,
    fun b I => ⟨(M b I).1,(M b I).2.1,(M b I).2.2,mod3 b I⟩⟩
  apply ForestSlotBound.bound (fun b => run (x b) t) (Nat.sub_pos_of_lt T)
  intro b I
  obtain ⟨e,l,p⟩ := L b (s I)
  refine ⟨?_,l,(M b I).2.2,mod3 b I,?_⟩
  · rw [←shifted,Nat.add_sub_of_le T.le,e]
  · rw [←shifted]
    exact p _ (by omega)

open Lean in
run_cmd do
  let n := `ForestSlotPack.pack
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in #[`ForestSlotSelect.select,`ForestSlotMod.fork,`ForestSlotBound.bound] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"
end ForestSlotPack
