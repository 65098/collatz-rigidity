import ForestOddMask

namespace ForestOddMaskLag
open ForestGateFamily IslandPortRatioRelayDrop FloorVisits CrossScale Clock24
open ForestOddRank ForestOddMask Finset

def Late (n t i x y : ℕ) := ∃ s j : ℕ,height n/3≤s ∧ s<j ∧ j<t ∧
  odds x j=i ∧ odds y s=i ∧ run x j%2=1 ∧ run y s%2=1 ∧
  2^(stop n)<run x j ∧ run x j<2^(height n/2)

theorem later {n t q z x y i : ℕ} (X : Landing (2^(stop n)) x z t)
    (E : odds x t=q) (F : odds y t=q) (p : x%2^(height n/3)=y%2^(height n/3))
    (I : i<q) (h : code (height n/2) (2^t*z) t q y i < code (height n/2) (2^t*z) t q x i) :
    Late n t i x y := by
  have b : 2^t*z<3*2^(height n/2)*(3^(q-1-i)*stamp x t i) := by
    by_contra ne
    unfold code at h
    rw [if_neg ne] at h
    omega
  have lt : stamp y t i < stamp x t i := by
    by_contra! l
    have a := b.trans_le (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ l))
    rw [code,if_pos a,code,if_pos b] at h
    omega
  obtain ⟨j,J,o,g,v⟩ := value (x:=x) (t:=t) (i:=i) (by rwa [E])
  obtain ⟨s,_,u,w,f⟩ := value (x:=y) (t:=t) (i:=i) (by rwa [F])
  rw [v,f] at lt
  have l := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp lt
  have R : height n/3≤s := by
    by_contra! L
    obtain ⟨w1,w2⟩ := ForestMixedPrefix.prefix p s L.le
    obtain ⟨d,a⟩ := Nat.exists_eq_add_of_le l
    rw [a,ChargeLanding.splitOdds,odds,w1,w2 L,w,u] at o
    omega
  have H := ForestOddWeight.weight J o g
  rw [X.1,E] at H
  rw [v] at b
  have small := Nat.lt_of_mul_lt_mul_left (Nat.lt_of_mul_lt_mul_right (H.trans_lt b))
  exact ⟨s,j,R,l,J,o,u,g,w,X.2.2 j J,small⟩

theorem lag {n t q z x y i : ℕ} (X : Landing (2^(stop n)) x z t)
    (Y : Landing (2^(stop n)) y z t) (E : odds x t=q) (F : odds y t=q)
    (p : x%2^(height n/3)=y%2^(height n/3))
    (I : i∈changed (height n/2) (2^t*z) t q x y) :
    Late n t i x y ∨ Late n t i y x := by
  obtain ⟨l,e⟩ := mem_filter.mp I
  rcases lt_or_gt_of_ne e with h|h
  · exact Or.inr (later Y F E p.symm (mem_range.mp l) h)
  exact Or.inl (later X E F p (mem_range.mp l) h)

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestOddMaskLag.later, #[`ForestOddRank.value,`ForestOddWeight.weight,
        `ForestMixedPrefix.prefix,`ChargeLanding.splitOdds,`ForestOddMask.code]),
      (`ForestOddMaskLag.lag, #[`ForestOddMaskLag.later,`ForestOddMask.changed])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end ForestOddMaskLag
