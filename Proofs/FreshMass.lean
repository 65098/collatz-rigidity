import Proofs.ClockTransfer
import Proofs.AntichainMass

namespace Competition
open FirstClock CrossScale Clock24 WordCover OddCharge TripleAverage
open Classical

theorem freshUnique {x b s t r u : Nat} (p : Fresh x b s t) (q : Fresh x b r u) :
    t=u ∧ s=r := by
  have e : t=u := by
    by_cases h : t<u
    · exact False.elim (q.2 t h p.1.1)
    by_cases g : u<t
    · exact False.elim (p.2 u g q.1.1)
    omega
  subst u
  exact ⟨rfl,Nat.add_left_cancel (p.1.2.trans q.1.2.symm)⟩

theorem otherEdge (x b s u z : Nat) (p : T z=run x (u+1)) (g : z≠run x u) :
    Fresh x b s (u+1) ↔ run b u=z ∧ odds b u+s+z%2=odds x (u+1) := by
  rw [lastTest]
  constructor
  · rintro ⟨⟨r,o⟩,h⟩
    rw [← p,run] at r
    rw [run] at p
    have e : run b u=z := by
      unfold T at p r
      split at p <;> split at p <;> split at r <;> omega
    rw [odds,e] at o
    exact ⟨e,by omega⟩
  · rintro ⟨r,h⟩
    exact ⟨⟨by rw [run,r,p],by rw [odds,r]; omega⟩,by rw [r]; exact g⟩

theorem freshTransfer (x t Y n a v D B : Nat) (vt : v<t) (nv : v<n) (cap : 2^v*a<B) :
    bit (Fresh x (2^v*a) n t) * atom Y n a (D+v) =
    bill (fun b => if run b v=a then
      bit (Fresh x b (n-odds b v) t) * atom Y (n-odds b v) b D else 0) B := by
  rw [cutMass Y n a v D B nv cap,← scale]
  apply sumEq
  intro b _
  by_cases e : run b v=a
  · have z := oddsBound b v
    rw [if_pos e,if_pos e,translate x b _ t v vt,e,Nat.sub_add_cancel (by omega : odds b v≤n)]
  · simp [e]

theorem firstMass (x s b B L : Nat) (w : Nat → Nat) :
    bill (fun t => bill (fun i => w (b+i)*bit (Fresh x (b+i) s t)) B) L ≤
    bill (fun i => w (b+i)) B := by
  rw [swap (fun t i => w (b+i)*bit (Fresh x (b+i) s t))]
  apply HubVariance.mono
  intro i _
  rw [scale]
  have h := CollatzResearch.exclusiveBill (Fresh x (b+i) s) L
    (fun _ _ _ _ p q => (freshUnique p q).1)
  simpa using Nat.mul_le_mul_left (w (b+i)) h

end Competition
