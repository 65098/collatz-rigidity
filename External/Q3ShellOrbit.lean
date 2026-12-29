-- Lean 4.30.0-rc2. Clocks t i measured in shortcut steps.
import Q3ShellPrefix
import ChargeLanding
namespace Q3ShellOrbit
open Finset CrossScale Clock24 ChargeLanding

def clear (N x : ℕ) := ∀ d : ℕ, 0<d → 0<odds x d → odds x d≤N → run x d ≠ x

theorem transport (z a b k : ℕ) (p : a<b) (q : b≤k) (r : run z a=run z b) :
    run (run z k) (b-a)=run z k ∧ odds (run z k) (b-a)+odds z a=odds z b := by
  have u : k+(b-a)=b+(k-a) := by omega
  have v : k=a+(k-a) := by omega
  constructor
  · rw [← shifted,u,shifted z b,← r,← shifted,← v]
  · have e := congrArg (odds z) u
    rw [splitOdds,splitOdds z b,←r] at e
    have f := splitOdds z a (k-a)
    rw [←v] at f
    omega

theorem mono (z a b : ℕ) (p : a≤b) : odds z a ≤ odds z b := by
  have f := splitOdds z a (b-a)
  rw [Nat.add_sub_of_le p] at f
  omega

theorem halving (x d : ℕ) (w : odds x d=0) : run x d≤x ∧ (0<d → 0<x → run x d<x) := by
  induction d with
  | zero => simp [run]
  | succ d ih =>
    rw [odds] at w
    have a := (ih (by omega)).1
    rw [run,T,if_pos (show run x d%2=0 by omega)]
    omega

theorem bound {z N H c : ℕ} {t : ℕ → ℕ} {S : Finset ℕ}
    (win : ∀ i∈S, i≤N ∧ odds z (t i)=c+i)
    (p : ∀ i∈S, 0<run z (t i) ∧ run z (t i)<2^H)
    (safe : ∀ i∈S, clear N (run z (t i))) :
    S.card ≤ 32*2^Q3ShellCount.cut H := by
  apply Q3ShellPrefix.aggregate (x:=fun i => run z (t i)) p
  intro h _ i I _ j J _ l e k K
  by_contra! w
  obtain ⟨_,a⟩ := win i I
  obtain ⟨_,b⟩ := win j J
  obtain ⟨d,f⟩ := win k K
  have g : t i<t j := by
    by_contra! u
    have := mono z _ _ u
    omega
  have u : t j+h≤t k := by
    by_contra! v
    have := mono z (t k) (t j+h) v.le
    rw [splitOdds] at this
    have := Q3ParityShell.length (run z (t j)) h
    omega
  rw [← shifted,← shifted] at e
  obtain ⟨eq,od⟩ := transport z (t i+h) (t j+h) (t k) (by omega) u e
  have A := mono z (t i) (t i+h) (by omega)
  have B := mono z _ _ u
  have pos : 0 < odds (run z (t k)) (t j+h-(t i+h)) := by
    by_contra! m
    have D := (halving _ _ (Nat.eq_zero_of_le_zero m)).2 (by omega) (p k K).1
    exact D.ne eq
  exact safe k K _ (by omega) pos (by omega) eq
#print axioms bound
end Q3ShellOrbit
