import SpineShift
namespace ClockSection
open CrossScale Clock24 ChargeLanding SpineShift
def Section (x v : Nat) :=
  v%2=1 ∧ ∃ a t, run v a=run x t ∧ odds v a+1=odds x t

theorem antichain {x v w i : Nat} (free : ∀ j l, run x j=run x l → j=l)
    (hv : Section x v) (hw : Section x w) (e : run v i=w) : i=0 := by
  obtain ⟨o,a,t,p,h⟩ := hv
  obtain ⟨_,b,u,q,k⟩ := hw
  have r : run v (i+b)=run x u := by rw [shifted,e,q]
  have l := (lock free p r).2
  rw [splitOdds,e] at l
  cases i with
  | zero => rfl
  | succ i =>
    have pos (n : Nat) : 0< odds v (n+1) := by
      induction n with
      | zero => simp [odds,run,o]
      | succ n ih => rw [odds]; omega
    have := pos i
    omega

theorem through {x v b d s n : Nat}
    (eq : run v d=b) (cnt : odds v d+1=s)
    (hit : run b n=run x n) (clock : odds b n+s=odds x n) :
    run v (d+n)=run x n ∧ odds v (d+n)+1=odds x n := by
  rw [shifted,splitOdds,eq]; exact ⟨hit,by omega⟩

theorem recover {x v d t : Nat}
    (hit : run v (d+t)=run x t) (clock : odds v (d+t)+1=odds x t) :
    run (run v d) t=run x t ∧ odds (run v d) t+(odds v d+1)=odds x t := by
  rw [shifted] at hit
  rw [splitOdds] at clock
  exact ⟨hit,by omega⟩
#print axioms antichain
#print axioms through
#print axioms recover
end ClockSection
