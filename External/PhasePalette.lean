import StripTiles

namespace PhasePalette
open GuardClockReuse StripClock IslandPortStamp

def code (h : ℕ) (p : ℤ × ℤ) : Fin (8*(2*span h+1)) :=
  ⟨8 * min (p.1+(span h:ℤ)).toNat (2*span h) + (p.2 % 8).toNat, by omega⟩

private theorem ratio {n y z : ℕ} (a : Bin n y) (b : Bin n z) :
    Real.log z - Real.log y ≤ 2*Real.log 3 := by
  have c := Nat.two_pow_pos n
  obtain ⟨ya,yb⟩ := a
  obtain ⟨za,zb⟩ := b
  rw [pow_add] at zb
  have yp : (0:ℝ)< y := by exact_mod_cast (by omega : 0<y)
  have zp : (0:ℝ)< z := by exact_mod_cast (by omega : 0<z)
  have t : (z:ℝ) ≤ (3:ℝ)^2 * y := by exact_mod_cast (by omega : z ≤ 3^2 * y)
  have u := Real.log_le_log zp t
  rw [Real.log_mul (by norm_num) yp.ne', Real.log_pow] at u
  push_cast at u
  linarith

private theorem close {n K y z Y Z : ℕ} {u v V : ℤ}
    (a : Bin n y) (b : Bin n z) (c : Bin n Y) (d : Bin n Z)
    (sa : Stamp K y z u v) (sb : Stamp K Y Z u V) : v < V+8 := by
  have bound : 1/(2:ℝ)^(3*K)≤1 := by
    rw [div_le_iff₀ (by positivity), one_mul]
    exact one_le_pow₀ (by norm_num)
  have t := (abs_le.mp (sa.2.trans bound)).1
  have w := (abs_le.mp (sb.2.trans bound)).2
  by_contra! r
  have rr : (V:ℝ)+8 ≤ v := by exact_mod_cast r
  have j := mul_le_mul_of_nonneg_right rr (Real.log_pos (by norm_num : (1:ℝ)<3)).le
  have k := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<3)
  linarith only [ratio a b, ratio d c,t,w,j,k]

theorem injective {h y z Y Z : ℕ} {p q : ℤ × ℤ} (l : 2^128≤h)
    (a : StripTiles.Exact h (h/2) y z p.1 p.2)
    (b : StripTiles.Exact h (h/2) Y Z q.1 q.2)
    (e : code h p=code h q) : p=q := by
  have fit := (StripSpan.half l).1
  obtain ⟨A,B,sa,ua⟩ := StripTiles.data fit a le_rfl fit.2.1
  obtain ⟨C,D,sb,ub⟩ := StripTiles.data fit b le_rfl fit.2.1
  have E := congrArg Fin.val e
  dsimp only [code] at E
  have eq : p.1=q.1 := by omega
  have rem : p.2%8=q.2%8 := by omega
  rw [eq] at sa
  have f := close A B C D sa sb
  have g := close C D A B sb sa
  exact Prod.ext eq (by omega)

open Lean in
run_cmd do
  for (n,deps) in #[
      (``close, #[``ratio, `Real.one_sub_inv_le_log_of_pos]),
      (`PhasePalette.injective, #[`StripSpan.half, `StripTiles.data, `PhasePalette.code, ``close])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end PhasePalette
