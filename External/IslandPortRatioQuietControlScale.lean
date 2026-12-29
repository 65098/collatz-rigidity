-- Lean 4.30.0-rc2. The all-column inequality test alone admits at least 2^(B-k-floor(B/1000)) labels.
import IslandPortRatioQuietControl
namespace IslandPortRatioQuietControlScale
open Finset Classical IslandPortRatioQuietControl ForestGateFamily GuardLinkJumpBox StripTriStamp
open ForestPoolPairs GuardLinkQuietDen
noncomputable section
variable {n : ℕ}
theorem control (a : 2^128≤n) (k : ℕ) (P : Pair n) (i : Arm n) :
    let R := radix n
    let u := fun j => den P j i
    let v := den P i
    ∃ W : Finset ℕ,2^(height n-k-height n/1000)≤W.card ∧
      (∀ x∈W,R*x≤2^(height n-k)) ∧
      ∀ j,∀ x∈W,∀ y∈W,
        |v j*(Y R u v j x-Y R u v j y)-u j*((R:ℤ)*x-R*y)| < v j := by
  intro R u v
  let b := height n-k
  let t := height n/1000
  let N := Fintype.card (Arm n)
  have p : 0<R := Nat.two_pow_pos _
  have d := ForestRatioScale.scale (t:=N+1) a
    (by simp [N,Arm,IslandPortRatioRelay.Col,mul_comm])
  have cap : R^N*(2^(b-t)-1)≤2^b/R := by
    apply (Nat.le_div_iff_mul_le p).mpr
    rw [mul_right_comm,←pow_succ]
    by_cases e : t≤b
    · apply le_trans (Nat.mul_le_mul d (Nat.sub_le _ _))
      unfold b t at *
      rw [←pow_add,Nat.add_sub_of_le e]
    rw [Nat.sub_eq_zero_of_le (le_of_not_ge e),pow_zero,Nat.sub_self,mul_zero]
    exact Nat.zero_le _
  obtain ⟨W,s,m,H⟩ := simultaneous (v:=v) p (fun j => positive P i j) u
    (range (2^b/R+1)) (2^(b-t)-1) (by rw [card_range];exact Nat.lt_succ_of_le cap)
  exact ⟨W,by change 2^(b-t)≤_;omega,fun x X => by
    rw [mul_comm];exact (Nat.le_div_iff_mul_le p).mp (Nat.le_of_lt_succ (mem_range.mp (s X))),H⟩
#print axioms control
end
end IslandPortRatioQuietControlScale
