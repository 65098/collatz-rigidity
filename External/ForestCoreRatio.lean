import GuardDualTable
import IslandPortRatioPhase

namespace ForestCoreRatio
open ForestDualGate ForestGateFamily GuardDualTable IslandPortRatioWalk IslandPortRatioPhase
open StripGatePixel StripGateDual FloorVisits CrossScale Clock24 OddCharge Finset Classical

def cut (n : ℕ) := height n + 4 - bits n

variable {n : ℕ}
def second (D : Data n) (j : Fin (n+1)) :=
  phase (D.h j) (bits n) (D.v j) (D.t j) (p D j)

theorem near {D : Data n} (a : 2^128≤n) (d : Ok D) (j : Fin (n+1)) :
    first D j ≤ second D j + 2 ∧ second D j ≤ first D j + 2 := by
  obtain ⟨b,s,f,g,i,k,u,v⟩ := d.2 j
  have t : twin (D.h j) (height n) (bits n) (X D j) (first D j) (second D j) :=
    ⟨_,_,_,_,f,g,i,k,u,v,rfl,rfl⟩
  have := pinBoth s (params a b).1 t
  omega

theorem orient {x y h i j z v : ℕ} (a : 2^128≤n) (r : height n<h)
    (l : 2^h≤x) (m : 2^h≤y)
    (f : Landing (2^height n) x z i) (g : Landing (2^height n) y v j)
    (e : odds x i ≤ odds y j)
    (u : phase h (bits n) z i (odds x i) ≤ phase h (bits n) v j (odds y j)+2)
    (w : phase h (bits n) v j (odds y j) ≤ phase h (bits n) z i (odds x i)+2) :
    align (walk (cut n) (odds y j - odds x i) z) (v/2^cut n) := by
  obtain ⟨p,t,_⟩ := IslandPortGateNormal.shape (n:=n) (by omega)
  have b : 7 ≤ bits n ∧ bits n ≤ height n := by
    unfold bits IslandPortGateNormal.lower;omega
  have hi {x z i : ℕ} (l : 2^h≤x) (f : Landing (2^height n) x z i) : 2^height n<2*z := by
    apply IslandPortGateDest.highSide f
    by_contra! c
    have q := f.1.trans_le f.2.1
    rw [Nat.eq_zero_of_le_zero c,run] at q
    exact (Nat.pow_lt_pow_right (by decide : 1<2) r).not_ge (l.trans q)
  let N := 2^(bits n-5)
  have eq : 2^cut n * (2*N) = 2^height n := by
    unfold N
    rw [← pow_succ',← pow_add,show cut n+(bits n-5+1)=height n by unfold cut;omega]
  have huge : 4≤N := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 2≤bits n-5)
  have c : 6*(3^odds x i*2^(h+1-bits n)) ≤ 2^i*2^cut n := by
    have z0 := ordered x i
    unfold base top at z0
    rw [f.1] at z0
    have k : 3^odds x i*2^h≤2^i*2^height n :=
      (Nat.mul_le_mul_left _ l).trans (z0.trans (Nat.mul_le_mul_left _ f.2.1))
    apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos h)
    calc
      _ ≤ 2^3*(3^odds x i*2^(h+1-bits n))*2^h := by gcongr;decide
      _ = (3^odds x i*2^h)*2^(h+1-bits n+3) := by rw [pow_add];ring
      _ ≤ (2^i*2^height n)*2^(h+1-bits n+3) := Nat.mul_le_mul_right _ k
      _ = _ := by
        rw [mul_assoc,← pow_add,mul_assoc,← pow_add,
          show height n+(h+1-bits n+3)=cut n+h by unfold cut;omega,pow_add 2 i,pow_add 2 (cut n)]
  obtain ⟨q,jq⟩ := Nat.exists_eq_add_of_le e
  rw [jq] at u w ⊢
  rw [Nat.add_sub_cancel_left]
  obtain ⟨s,t⟩ := phaseClose u w c
  have z1 := hi l f
  have v1 := hi m g
  rw [← eq,mul_left_comm] at z1 v1
  exact transfer huge (by omega) (eq.ge.trans' f.2.1) (by omega) (eq.ge.trans' g.2.1) s t

theorem directions {D : Data n} (a : 2^128≤n) (d : Ok D) (j : Fin (n+1)) :
    (o D j ≤ p D j → align (walk (cut n) (p D j-o D j) (D.z j)) (D.v j/2^cut n)) ∧
    (p D j ≤ o D j → align (walk (cut n) (o D j-p D j) (D.v j)) (D.z j/2^cut n)) := by
  obtain ⟨b,s,f,g,_⟩ := d.2 j
  have l := (mem_filter.mp (edgeOf (mem_filter.mp s).1)).2.1
  have m := l.trans (Nat.le_succ _)
  have r : height n < D.h j := by have := b.1; unfold height; omega
  obtain ⟨u,v⟩ := near a d j
  exact ⟨fun e => orient a r l m f g e u v,fun e => orient a r m l g f e v u⟩

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestCoreRatio.near, #[`StripGateDual.pinBoth, `ForestDualGate.params]),
      (`ForestCoreRatio.orient, #[`OddCharge.ordered, `IslandPortRatioPhase.phaseClose,
        `IslandPortRatioPhase.transfer]),
      (`ForestCoreRatio.directions, #[`ForestCoreRatio.near, `ForestCoreRatio.orient])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestCoreRatio
