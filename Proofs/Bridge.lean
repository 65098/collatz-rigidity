import GateTest
import TripleRigidity

namespace CollatzResearch
open TriplePath CrossScale GateTest

theorem shortcutInvariant (x : Nat) : hits x = hits (T x) := by
  rw [hitStep x]
  by_cases e : x % 2 = 0
  · simp [C,T,e]
  · have h : C (C x) = T x := by
      simp only [C,T,if_neg e]
      rw [if_pos (show (3*x+1)%2 = 0 by omega)]
    exact (hitStep (C x)).trans (congrArg hits h)

theorem fromStep (x : Nat) (h : Converges (T x)) : Converges x := by
  obtain ⟨n,hn⟩ := h
  have shift : ∀ j, run x (j+1) = run (T x) j := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih => exact congrArg T ih
  exact ⟨n+1,(shift n).trans hn⟩

theorem ordinary_iff_shortcut (x : Nat) : hits x ↔ Converges x := by
  constructor
  · rintro ⟨n,h⟩
    induction n using Nat.strongRecOn generalizing x with
    | ind n ih =>
      cases n with
      | zero => change x = 1 at h; subst x; exact ⟨0,rfl⟩
      | succ n =>
        apply fromStep
        by_cases e : x % 2 = 0
        · have step : T x = C x := by simp [T,C,e]
          rw [step]
          exact ih n (by omega) _ h
        · cases n with
          | zero =>
            change C x = 1 at h
            simp only [C,if_neg e] at h
            omega
          | succ j =>
            have step : C (C x) = T x := by
              simp only [C,T,if_neg e]
              rw [if_pos (show (3*x+1)%2 = 0 by omega)]
            rw [← step]
            exact ih j (by omega) _ h
  · rintro ⟨n,h⟩
    have eq : hits x = hits (run x n) := by
      clear h
      induction n with
      | zero => rfl
      | succ i ih => exact ih.trans (shortcutInvariant _)
    rw [eq,h]
    exact ⟨0,rfl⟩

theorem gates_iff_pairs :
    Test ↔ ∀ k, joins (24*k+3) (24*k+4) := by
  rw [equivalent, ← collatz_iff]
  simp only [ordinary_iff_shortcut]
end CollatzResearch
