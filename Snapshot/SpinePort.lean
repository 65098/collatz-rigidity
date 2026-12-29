import SpineMedian
import Proofs.EntryClock
namespace SpinePort
open SpineShift CrossScale Clock24 ChargeLanding CollatzResearch

theorem first {x w y k h t : Nat} (free : ∀ i j,run x i=run x j → i=j)
    (p : Arr w y k h) (a : T w=run x (t+1)) (alt : w≠run x t) :
    EntryWindow.Entry x y (t+1) (k+1) (h+w%2) := by
  rw [entryOnClock]
  refine ⟨by rw [run,p.1,a],by rw [odds,p.1,p.2],?_⟩
  intro j hj l e
  have z : w=run x (l+(k-j)) := by
    rw [shifted,← e,← shifted,Nat.add_sub_of_le (by omega),p.1]
  have r : run x (l+(k-j)+1)=run x (t+1) := by rw [run,← z,a]
  have c := free _ _ r
  exact alt (by rwa [show l+(k-j)=t by omega] at z)

theorem incompatible {x w y k h t s n : Nat} (free : ∀ i j,run x i=run x j → i=j)
    (p : Arr w y k h) (a : T w=run x (t+1))
    (q : FirstClock.AtTime x y s n) :
    k=t ∧ h+w%2+s=odds x (t+1) := by
  have E : run y (k+1)=run x (t+1) := by rw [run,p.1,a]
  obtain ⟨i,j⟩ := lock free E q.1
  rw [odds,p.1,p.2] at j
  have := q.2
  omega

#print axioms first
#print axioms incompatible
end SpinePort

namespace SpinePort
open OddCharge TripleAverage HubVariance

-- Each surviving source is routed to one of Q images. Each image has
-- central mass bounded by the same sum of n exact-clock counts.
theorem route (f e g : Nat → Nat) (n Q A D : Nat) (hn : 0<n)
    (budget : A ≤ bill g Q + bill e Q) (cost : ∀ i<Q, e i ≤ D)
    (cover : ∀ i<Q, g i ≤ bill f n) :
    ∃ j<n, A ≤ Q*(n*f j + D) := by
  obtain ⟨j,hj,b⟩ := peak f n hn
  have s := mono g (fun _ => bill f n) Q cover
  have t := mono e (fun _ => D) Q cost
  rw [SpineMass.flat] at s t
  refine ⟨j,hj,?_⟩
  rw [Nat.mul_add]
  have u := Nat.mul_le_mul_left Q b
  omega

#print axioms route
end SpinePort
