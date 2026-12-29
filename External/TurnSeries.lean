import TurnDensity
import LeakSeries

namespace TurnSeries
open GateTest OrbitPower TurnBudget OrbitLeak

private theorem chooseScale (H : ℕ) :
    ∃ k q : ℕ, H ≤ k ∧ 2 < q ∧ 16*2^k < q ∧ q ≤ 64*2^k ∧ TurnMesh.Dense q := by
  obtain ⟨q,hq,a⟩ := LogApprox.dense (2^(H+5))
  have hp := Nat.two_pow_pos (H+5)
  let k := q.log2 - 5
  have h : H+5 ≤ q.log2 := (Nat.le_log2 (by omega)).mpr hq.le
  have e : q.log2 = k+5 := by unfold k; omega
  have u := Nat.log2_self_le (show q≠0 by omega)
  have v : q < 2^(q.log2+1) := Nat.lt_log2_self
  rw [e,pow_add] at u
  rw [e,show k+5+1=k+6 by omega,pow_add] at v
  have := Nat.two_pow_pos k
  exact ⟨k,q,by omega,by omega,by omega,by omega,a⟩

private theorem cost {N c q D : ℕ}
    (b : N ≤ c*(384*c*D + 6*q*(6*B N+3)))
    (lo : 768*c*c*D < N) (hi : 864*c*q*(shell (4*N)+1) < 4*N) : False := by
  have proj : B N ≤ 3*shell (4*N) := by
    unfold B shell
    rw [show 2*(4*N)=8*N by omega]
    exact OrbitProject.project N
  have p := Nat.mul_le_mul_left (c*(6*q)) (show 6*B N+3 ≤ 18*(shell (4*N)+1) by omega)
  have r : 8*(c*(6*q)*(18*(shell (4*N)+1))) = 864*c*q*(shell (4*N)+1) := by ring
  have l : 2*(c*(384*c*D)) = 768*c*c*D := by ring
  rw [← l] at lo
  rw [← r] at hi
  rw [Nat.mul_add,← Nat.mul_assoc c (6*q)] at b
  omega

theorem obstruction (bad : ∃ x, 0<x ∧ ¬Converges x)
    (debts : ∀ C : ℕ, ∃ H : ℕ, ∀ k≥H, ∀ d : ℕ, C*debt (2^k) d < 2^d*2^k)
    (small : ∀ C : ℕ, ∃ H : ℕ, ∀ k≥H, C*(shell (2^k)+1) < 2^k) : False := by
  obtain ⟨c,L,both⟩ := BoundaryDensity.both bad
  obtain ⟨H,hd⟩ := debts (768*c*c)
  obtain ⟨k,q,hk,b,l,u,dense⟩ := chooseScale (H+L)
  obtain ⟨m,hm⟩ := small (864*c*q)
  let d := m+2
  let N := 2^d*2^k
  have kp := Nat.two_pow_pos k
  have mp := Nat.two_pow_pos m
  have dp : 2^d = 4*2^m := by unfold d; rw [pow_add,mul_comm]; rfl
  have kn : 2^k ≤ N := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos d)
  have kl : L ≤ 2^k := by have := Nat.lt_two_pow_self (n := k); omega
  have big : 2 ≤ N := by
    have : 2^d ≤ N := Nat.le_mul_of_pos_right _ kp
    omega
  have room : 4*N < q*2^m := by
    unfold N
    rw [dp,show 4*(4*2^m*2^k)=16*2^k*2^m by ring]
    exact Nat.mul_lt_mul_of_pos_right l mp
  have bound := OrbitMix.bound (TurnMesh.net b room dense) (K:=2^k) (L:=2^d)
    rfl (by omega) big u (both N (kl.trans kn)).1 (both _ kl).2
  have high := hm (2+d+k) (by unfold d; omega)
  rw [pow_add,pow_add,show (2 : ℕ)^2=4 by decide,Nat.mul_assoc 4] at high
  have low := lt_of_le_of_lt (Nat.mul_le_mul_left (768*c*c) (carry (2^k) d)) (hd k (by omega) d)
  exact cost bound low high

theorem not_summable (bad : ∃ x, 0<x ∧ ¬Converges x) :
    ¬ Summable LeakSeries.term := fun hs =>
  obstruction bad (LeakSeries.uniform hs) (LeakSeries.small hs)

theorem criterion : (∀ x, 0<x → Converges x) ↔ Summable LeakSeries.term := by
  constructor
  · intro all
    have zero : LeakSeries.term = fun _ => 0 := by
      funext h
      have v : (fun t => 2^h≤t ∧ OrbitWindows.Boundary t) = (fun _ : ℕ => False) := by
        funext t
        exact propext ⟨fun a => a.2.2 (all _ (Nat.succ_pos _)),False.elim⟩
      have z (n : ℕ) : PrimitiveRoots.tally (fun _ => False) n = 0 := by
        unfold PrimitiveRoots.tally
        induction n with
        | zero => rfl
        | succ n ih => rw [OddCharge.bill,ih]; simp [WordCover.bit]
      unfold LeakSeries.term shell
      rw [v,z]
      simp
    rw [zero]
    exact summable_zero
  · intro hs x p
    exact Classical.byContradiction fun bad => not_summable ⟨x,p,bad⟩ hs

open Lean in
run_cmd do
  let env ← getEnv
  for (n,deps) in #[
      (`TurnSeries.obstruction, #[`OrbitMix.bound, `OrbitLeak.carry, `BoundaryDensity.both,
          `TurnMesh.net]),
      (`TurnSeries.not_summable, #[`TurnSeries.obstruction, `LeakSeries.uniform, `LeakSeries.small]),
      (`TurnSeries.criterion, #[`TurnSeries.not_summable])] do
    let some ci := env.find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end TurnSeries
