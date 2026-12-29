import Proofs.Competition
import FirstClock

namespace Competition
open CrossScale Clock24 ChargeLanding OddCharge TripleAverage

theorem oddsBound (x t : Nat) : odds x t ≤ t := by
  induction t with
  | zero => exact Nat.le_refl _
  | succ t ih => rw [odds]; omega

-- Split off v final shortcut steps. No odd endpoint assumption.
theorem cutCount (Y n a v d B : Nat) (nv : v<n) (cap : 2^v*a<B) :
    exactCount Y n a (d+v) =
    bill (fun b => if run b v=a then exactCount Y (n-odds b v) b d else 0) B := by
  have e (b : Nat) : exactCount Y (n-odds b v) b d = bill (cell (n-odds b v) b d) Y := by
    have := oddsBound b v
    rw [exactCount,if_neg (by omega)]
  let f := fun b y => if run b v=a then cell (n-odds b v) b d y else 0
  have g (b : Nat) : (if run b v=a then exactCount Y (n-odds b v) b d else 0) =
      bill (f b) Y := by
    by_cases h : run b v=a <;> simp [f,h,e,empty]
  simp only [g]
  rw [swap f,exactCount,if_neg (by omega)]
  apply sumEq
  intro y _
  have r (b : Nat) : f b y = if b=run y d then f b y else 0 := by
    by_cases h : b=run y d
    · simp [h]
    · simp [h,f,cell,Ne.symm h]
  conv => rhs; arg 1; ext b; rw [r b]
  rw [single B (run y d) (fun b => f b y)]
  rw [cell,shifted,splitOdds]
  by_cases h : run (run y d) v=a
  · have z := sourceBound (run y d) v
    rw [h] at z
    have u := oddsBound (run y d) v
    have q : odds y d + odds (run y d) v=n ↔ odds y d=n-odds (run y d) v := by omega
    simp [f,h,cell,q,show run y d<B by omega]
  · simp [f,h]

-- Numerator for the dyadic mass at absolute cutoff D (denominator 2^D).
def atom (Y n a D : Nat) :=
  bill (fun t => 2^(D-t) * exactCount Y n a t) (D+1)

theorem cutMass (Y n a v D B : Nat) (nv : v<n) (cap : 2^v*a<B) :
    atom Y n a (D+v) =
    bill (fun b => if run b v=a then atom Y (n-odds b v) b D else 0) B := by
  let f := fun t => 2^(D+v-t) * exactCount Y n a t
  have z (k : Nat) (p : k≤v) : bill f k=0 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have u : cell n a k = fun _ => 0 := by
        funext y
        have := oddsBound y k
        simp [cell,show odds y k≠n by omega]
      rw [bill,ih (by omega)]
      simp [f,exactCount,show n≠0 by omega,u,empty]
  have s (k : Nat) : bill f (k+v) = bill (fun t => f (t+v)) k := by
    induction k with
    | zero => simpa [bill] using z v (Nat.le_refl _)
    | succ k ih => rw [show k+1+v=k+v+1 by omega,bill,ih,bill]
  let g := fun b t => if run b v=a then 2^(D-t)*exactCount Y (n-odds b v) b t else 0
  have r (b : Nat) : (if run b v=a then atom Y (n-odds b v) b D else 0) =
      bill (g b) (D+1) := by
    by_cases h : run b v=a <;> simp [atom,g,h,empty]
  simp only [r]
  change bill f (D+v+1) = _
  rw [show D+v+1=D+1+v by omega,s,swap g]
  apply sumEq
  intro t _
  unfold f
  rw [cutCount Y n a v t B nv cap,← scale]
  apply sumEq
  intro b _
  by_cases h : run b v=a <;> simp [g,h,show D+v-(t+v)=D-t by omega]

example : atom 100 3 1 6 = atom 100 3 2 5 := by decide
end Competition
