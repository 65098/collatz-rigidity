import StripPoolDynamic
namespace ForestTopScale
open GuardDualFuture ForestGateFamily GuardDualTable StripPoolAfter StripPoolClock
open StripNearTest StripPreSpan StripPoolCharge FloorVisits CrossScale Clock24 Finset
open StripPoolScale
variable {n x y z v t u l m : ℕ}

theorem expLe (a : 2^128≤n) (Z : z∈shell n) (V : v+rad n<2^height n)
    (h : prec n*(2^l*z)≤(prec n+1)*(2^m*v)) : l≤m := by
  by_contra! lt
  have big := (StripPoolRates.room a).1
  have size : prec n*rad n=2^height n := by
    unfold prec rad g
    rw [←pow_add,Nat.sub_add_cancel (by omega)]
  have hi : 2^height n<2*z := by
    have low := (mem_Ioc.mp Z).1
    rw [show 2^height n=2*2^(height n-1) by rw [←pow_succ', Nat.sub_add_cancel (by omega : 1≤height n)]]
    omega
  have p : 0<prec n := Nat.two_pow_pos _
  have b : 2^m*(2*z)≤2^l*z := by
    rw [←mul_assoc,←pow_succ]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) lt)
  have c := (Nat.mul_le_mul_left (prec n) b).trans h
  rw [mul_left_comm,mul_left_comm (prec n+1)] at c
  have k := Nat.le_of_mul_le_mul_left c (Nat.two_pow_pos m)
  have w := Nat.mul_le_mul_left (prec n) (show v+rad n≤2*z by omega)
  rw [Nat.mul_add,size] at w
  rw [Nat.add_mul,one_mul] at k
  omega

theorem exclude (a : 2^128≤n) (S : Strong n z v) (Z : z∈shell n) (V : v∈shell n)
    (L : Landing (2^height n) x z t) (R : Landing (2^height n) y v u)
    (b : t≤M n) (c : u≤M n) (eq : odds x t=odds y u)
    (lo : z+rad n<2^height n) (hi : v+rad n<2^height n) :
    ¬Close (4*prec n) (2^l*x) (2^m*y) := by
  intro h
  have e := StripPoolScale.compare a Z V L R b c h
  rw [eq,mul_assoc,mul_assoc] at e
  have g := cancel (by positivity) e
  have E := (expLe a Z hi g.1).antisymm (expLe a V lo g.2)
  rw [E] at g
  exact S.2 ⟨0,Nat.zero_le _,0,Nat.zero_le _,fun j w => by omega,fun j w => by omega,
    cancel (Nat.two_pow_pos _) g⟩

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestTopScale.expLe, #[`StripPoolRates.room,`Nat.le_of_mul_le_mul_left]),
      (`ForestTopScale.exclude, #[`ForestTopScale.expLe,`StripPoolScale.compare,`StripPoolScale.cancel])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext,`Classical.choice,`Quot.sound].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestTopScale
