import SpinePort
namespace SpineRecord
open CrossScale Clock24 ChargeLanding SpineShift

theorem necessary {x b n s i a u : Nat}
    (free : ∀ j l, run x j=run x l → j=l)
    (p : FirstClock.AtTime x b s n) (q : run (run b i) a=run x u) :
    i+a=u ∧ odds b i + odds (run b i) a + s=odds x u := by
  rw [← shifted] at q
  obtain ⟨r,t⟩ := lock free p.1 q
  rw [splitOdds] at t
  have := p.2
  omega

theorem exactRecord {x b s i a u : Nat}
    (free : ∀ j l, run x j=run x l → j=l)
    (q : run (run b i) a=run x u) :
    (∃ n, FirstClock.AtTime x b s n) ↔
    i+a=u ∧ odds b i + odds (run b i) a + s=odds x u := by
  constructor
  · rintro ⟨n,p⟩
    exact necessary free p q
  · rintro ⟨r,t⟩
    refine ⟨u,?_,?_⟩
    · conv => lhs; rw [← r,shifted]
      exact q
    · conv => lhs; rw [← r,splitOdds]
      exact t
#print axioms exactRecord
end SpineRecord
