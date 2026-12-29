import ForestOddBudget
import ForestOddRank
import ForestOddWeight

namespace ForestOddLate
open Clock24 CrossScale ForestGateFamily ForestOddRank

theorem late {n a c x y t r k : ℕ} (le : a≤c) (lo : 2^(c-1)≤x) (w : y≤2^c)
    (T : t≤5*height n) (lt : x<y) (p : x%2^r=y%2^r) (m : x%3^k=y%3^k)
    (big : 2^(c+2-a)*(5*height n+1)≤2^r*3^k) (e : run x t=run y t)
    (q : odds x t=odds y t) (high : 2^t*run y t≤2*3^odds y t*y) :
    ∃ s j : ℕ,r≤s ∧ s<j ∧ j<t ∧ odds x j=odds y s ∧ run x j%2=1 ∧
      run y s%2=1 ∧ run x j<2^a ∧ c-1+3*(odds x j/2)≤j+a := by
  have ex := expand x t
  rw [e,q] at ex
  have base : 3^odds y t*y≤2^t*run y t := OddCharge.ordered y t
  have pos := (Nat.mul_pos (by positivity : 0<3^odds y t) (Nat.zero_le x |>.trans_lt lt)).trans_le base
  obtain ⟨i,I,h,b⟩ := ForestOddBudget.excess le w ((ForestGateFiber.oddCount y t).trans T)
    lt p m big pos base high
    (fun i => 3^(odds y t-1-i)*stamp x t i)
    (fun i => 3^(odds y t-1-i)*stamp y t i) ex (expand y t)
  obtain ⟨j,J,o,g,z⟩ := value (x:=x) (t:=t) (i:=i) (by rwa [q])
  obtain ⟨s,_,u,v,d⟩ := value I
  rw [z,d] at h
  have l := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (Nat.lt_of_mul_lt_mul_left h)
  have R : r≤s := by
    by_contra! L
    obtain ⟨w1,w2⟩ := ForestMixedPrefix.prefix p s L.le
    obtain ⟨a1,a2⟩ := Nat.exists_eq_add_of_le l
    rw [a2,ChargeLanding.splitOdds,odds,w1,w2 L,v,u] at o
    omega
  have H := ForestOddWeight.weight J o g
  rw [e,q] at H
  rw [z] at b
  have small := Nat.lt_of_mul_lt_mul_left (Nat.lt_of_mul_lt_mul_right (H.trans_lt b))
  exact ⟨s,j,R,l,J,o.trans u.symm,g,v,small,ForestOddWeight.time lo small.le⟩

open Lean in
run_cmd do
  let n := `ForestOddLate.late
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in #[`ForestOddRank.expand,`ForestOddRank.value,`OddCharge.ordered,`ForestGateFiber.oddCount,
      `ForestOddBudget.excess,`ForestMixedPrefix.prefix,`ChargeLanding.splitOdds,
      `ForestOddWeight.weight,`ForestOddWeight.time] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"
end ForestOddLate
