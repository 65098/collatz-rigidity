import StripGateDual

namespace ForestDualRightKey
open StripGateClock StripGateDual StripGatePixel StripLandingCell CrossScale Clock24
open OddCharge LandingTile MobileLedger Finset Classical

theorem nodeKey {h w x z t : ℕ} {Z : Finset (ℕ × ℕ)}
    (d : node h (w+1) z (odds x t) t x) (l : w≤h+1) (a : (z,odds x t)∈Z) :
    phase h w z t (odds x t) ∈ keys w Z := by
  apply mem_image.mpr
  have g : 3^odds x t*2^h ≤ 2^t*z := by
    have g := ordered x t
    unfold base top at g
    rw [d.2.2.1] at g
    exact (Nat.mul_le_mul_left _ d.1).trans g
  have hit0 : ∃ a∈({1,2}:Finset ℕ), tile a z (odds x t) h t := by
    have s := (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<2)
      (by omega : 1≤w+1))).trans d.2.2.2.2
    change 2*loss x t ≤ top x t at s
    have n := ForkCollision.lossEq x t
    unfold top at s n;rw [d.2.2.1] at s n
    have q := Nat.mul_lt_mul_of_pos_left d.2.1 (by positivity : 0<3^odds x t)
    rw [pow_succ' 2,mul_left_comm] at q
    by_cases y : 2^t*z<2*(3^odds x t*2^h)
    · exact ⟨1,by simp,by unfold StripGatePixel.tile hit;rw [one_mul];exact ⟨g,y⟩⟩
    exact ⟨2,by simp,by unfold StripGatePixel.tile hit;omega⟩
  obtain ⟨a0,u,r0⟩ := hit0
  exact ⟨((z,odds x t),a0),mem_product.mpr ⟨a,u⟩,(label r0 l).symm⟩

theorem rightKey {x h b w p r : ℕ} {V : Finset ℕ}
    (s : x∈StripGateDual.both h) (u : valid h b w) (t : twin h b w x p r)
    (a : ∀ j v, FloorVisits.Landing (2^b) (x+1) v j → v∈V) (J : ℕ) (l : h≤J) :
    r ∈ StripGatePixel.keys w (V ×ˢ range (6*J+1)) := by
  have hv := a
  obtain ⟨i,j,z,v,f,m,_,y,_,_,rfl,rfl⟩ := t
  have a := (mem_filter.mp s).1
  have b0 : w≤h+1 := by unfold valid span at u;omega
  have q : StripLandingCell.node h (w+1) v (odds (x+1) j) j (x+1) := by
    refine ⟨(mem_filter.mp (edgeOf a)).2.1.trans (Nat.le_succ _),room a,m.1,rfl,?_⟩
    apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos (gap h))
    rw [← mul_assoc,← pow_add]
    apply le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<2)
      (show gap h+(w+1)≤b by unfold valid span at u;omega)))
    have l := MobileOctaves.pay m 1
    rw [mul_one] at l
    exact l.trans (Nat.mul_le_mul_right _
      ((MobileTail.flat (2^b) (x+1) j).trans (y.trans (Nat.lt_log2_self (n:=6*h)).le)))
  have o : odds (x+1) j ≤ j := by
    clear * - x j
    induction j with
    | zero => exact le_rfl
    | succ j ih => rw [odds]; omega
  exact nodeKey q b0 (mem_product.mpr ⟨hv j v m,mem_range.mpr (by omega)⟩)

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestDualRightKey.nodeKey, #[`StripGatePixel.label, `ForkCollision.lossEq]),
      (`ForestDualRightKey.rightKey, #[`ForestDualRightKey.nodeKey, `StripGateDual.room,
        `MobileOctaves.pay, `MobileTail.flat])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestDualRightKey
