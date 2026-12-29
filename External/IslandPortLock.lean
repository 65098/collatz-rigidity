-- Lean 4.30.0-rc2. No branching between the two clocks of a true affine family.
import IslandPortSuffix
namespace IslandPortLock
open IslandPortAverage IslandPortPhase IslandPortMean IslandPortShear CrossScale Clock24
noncomputable section

theorem shift (r D i t : ℕ) : err (r+2^i*t) D i=err r D i := by
  obtain ⟨e,f⟩ := DeepFork.shadow r t i
  unfold err OddCharge.top OddCharge.base
  rw [e,f];push_cast;ring

theorem preErr {x X i j : ℕ} (D : ℕ) (e : x%2^i=X%2^i) (l : j ≤ i) :
    err x D j=err X D j := by
  have v := Nat.pow_dvd_pow 2 l
  have u : x%2^j=X%2^j := by
    rw [← Nat.mod_mod_of_dvd x v,e,Nat.mod_mod_of_dvd X v]
  have w (a : ℕ) : err a D j=err (a%2^j) D j := by
    simpa only [Nat.mod_add_div] using shift (a%2^j) D j (a/2^j)
  exact (w x).trans (by rw [u,← w X])

theorem back {x X D j : ℕ} (e : odds x j=odds X j) (w : err x D j=err X D j) :
    x%2^j=X%2^j := by
  have aux {y Y : ℕ} (g : y≤Y) (v : odds y j=odds Y j) (p : err y D j=err Y D j) :
      y%2^j=Y%2^j := by
    unfold err OddCharge.top OddCharge.base at p
    rw [v] at p
    have z := (div_left_inj' (show (3:ℝ)^odds Y j*2^D≠0 by positivity)).mp p
    have q : 2^j*run Y j+3^odds Y j*y=2^j*run y j+3^odds Y j*Y := by
      exact_mod_cast (by linarith : ((2^j*run Y j:ℕ):ℝ)+((3^odds Y j*y:ℕ):ℝ)=
        ((2^j*run y j:ℕ):ℝ)+((3^odds Y j*Y:ℕ):ℝ))
    apply (Nat.modEq_iff_dvd' g).mpr
    have c : Nat.Coprime (2^j) (3^odds Y j) :=
      ((by decide : Nat.Coprime 2 3).pow_left _).pow_right _
    apply c.dvd_of_dvd_mul_left
    exact ⟨run Y j-run y j,by rw [Nat.mul_sub,Nat.mul_sub];omega⟩
  rcases le_total x X with f|f
  · exact aux f e w
  exact (aux f e.symm w.symm).symm

theorem lock {x X D I J : ℕ} (e : odds x I=odds X I) (f : odds (x+1) J=odds (X+1) J)
    (l : (run (X+1) J:ℝ)-run (x+1) J =
      factor D x I J*((run X I:ℝ)-run x I)) (q : x%2^min I J=X%2^min I J) :
    x%2^max I J=X%2^max I J := by
  have z := sync e f l
  unfold skew at z
  rcases le_total I J with h|h
  · rw [min_eq_left h] at q
    rw [max_eq_right h]
    have u := back f (show err (x+1) D J=err (X+1) D J by linarith [preErr D q le_rfl])
    exact Nat.ModEq.add_right_cancel' 1 u
  rw [min_eq_right h] at q
  rw [max_eq_left h]
  have u : (x+1)%2^J=(X+1)%2^J := Nat.ModEq.add_right 1 q
  apply back (D:=D) e
  linarith [preErr D u le_rfl]

#print axioms lock
end
end IslandPortLock
