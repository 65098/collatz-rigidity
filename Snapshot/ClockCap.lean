import WidePacking
namespace ClockCap
open CrossScale Clock24 WordCover OddCharge FirstClock PortalCount
open Classical
def Before (x s n b : Nat) := unit b ∧ ∃ t, t≤n ∧ Fresh x b s t

theorem simultaneous (x s n Y : Nat) :
    10000^n*bill (fun b => bit (Before x s n b)) Y ≤ 13472^n*100000000 := by
  have q : bill (fun b => bit (Before x s n b)) Y ≤ cnt Y n (run x n) := by
    apply HubVariance.mono
    intro b _
    by_cases r : Before x s n b
    · obtain ⟨t,g,h⟩ := r.2
      have v := nested h.1.1 (n-t)
      rw [Nat.add_sub_of_le g] at v
      simp [bit,r,v,r.1]
    · simp [bit,r]
  exact Nat.le_trans (Nat.mul_le_mul_left _ q) (Nat.le_trans (cost _ _ _)
    (Nat.mul_le_mul_left _ (PortalWeights.cert _).2.1))

noncomputable def count (s Y q : Nat) (P : Nat → Prop) (d : Nat) :=
  bill (fun i => bit (odds i d=s ∧ run i d<Y ∧ P (run i d))) (q*2^d)
noncomputable def pooled (s Y q D : Nat) (P : Nat → Prop) :=
  bill (fun d => 2^(D-d)*count s Y q P d) (D+1)

theorem pooledBound (s Y q D : Nat) (P : Nat → Prop) :
    2*3^s * pooled s Y q D P ^ 2 ≤
      bill (fun z => bit (P z)) Y * ((D+1)^2*q*(D+2)*4^D) := by
  obtain ⟨d,g,h⟩ := TripleAverage.peak (fun d => 2^(D-d)*count s Y q P d) (D+1) (by omega)
  have e : 2*3^s * count s Y q P d ^ 2 ≤
      bill (fun z => bit (P z)) Y * (q*((d+2)*4^d)) := by
    simpa [count] using WidePacking.pull d 0 s Y q P
  have t := Nat.pow_le_pow_left h 2
  rw [Nat.mul_pow,Nat.mul_pow,Nat.pow_right_comm 2 (D-d) 2] at t
  apply Nat.le_trans (Nat.mul_le_mul_left _ t)
  rw [show 2^2=4 by decide,← Nat.mul_assoc ((D+1)^2),Nat.mul_left_comm (2*3^s)]
  apply Nat.le_trans (Nat.mul_le_mul_left _ e)
  rw [show (D+1)^2*4^(D-d)*(bill (fun z => bit (P z)) Y*(q*((d+2)*4^d))) =
    bill (fun z => bit (P z)) Y*((D+1)^2*q*(d+2)*(4^d*4^(D-d))) by ac_rfl,
    ← Nat.pow_add,Nat.add_sub_of_le (by omega : d≤D)]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega)))

theorem across (x s n Y q D : Nat) :
    10000^n*(2*3^s*pooled s Y q D (Before x s n)^2) ≤
      13472^n*100000000*((D+1)^2*q*(D+2)*4^D) := by
  apply Nat.le_trans (Nat.mul_le_mul_left _ (pooledBound _ _ _ _ _))
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (simultaneous _ _ _ _)
#print axioms simultaneous
#print axioms pooledBound
#print axioms across
end ClockCap
