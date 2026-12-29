import GuardLinkTopSlope
namespace ForestOctaveFall
open GuardLinkTopSlope

theorem upper {a b q t : ℕ} (h : 3^b≤2^a) (p : 0<b) (e : 2^t<3^q) :
    b*t<a*q := by
  have c := (Nat.pow_lt_pow_left e p.ne').trans_le (by
    rw [←pow_mul,mul_comm q,pow_mul]
    exact Nat.pow_le_pow_left h q : (3^q)^b≤(2^a)^q)
  rw [←pow_mul,←pow_mul,mul_comm t] at c
  exact Nat.lt_of_not_ge fun w => c.not_ge (Nat.pow_le_pow_right (by decide) w)

theorem lower {c d q t : ℕ} (h : 2^c≤3^d) (p : 0<d) (e : 3^q<2^t) :
    c*q<d*t := by
  have w := (Nat.pow_le_pow_left h q).trans_lt (by
    rw [←pow_mul,mul_comm d,pow_mul]
    exact Nat.pow_lt_pow_left e p.ne' : (3^d)^q<(2^t)^d)
  rw [←pow_mul,←pow_mul,mul_comm t] at w
  exact Nat.lt_of_not_ge fun r => w.not_ge (Nat.pow_le_pow_right (by decide) r)

theorem fall {a b c d m : ℕ} (T Q : ℕ → ℕ)
    (hi : 3^b≤2^a) (lo : 2^c≤3^d) (bp : 0<b) (dp : 0<d) (adj : a*d=b*c+1)
    (steps : ∀ i<m,T i≤T (i+1) ∧ Q i≤Q (i+1) ∧
      3^(Q (i+1)-Q i)<2^(T (i+1)-T i))
    (cap : 2^(T m-T 0)<2*3^(Q m-Q 0)) :
    b*m < (Q m-Q 0)+b*d := by
  have rank (k : ℕ) (s : k≤m) : T 0≤T k ∧ Q 0≤Q k ∧
      c*(Q k-Q 0)+k≤d*(T k-T 0) := by
    induction k with
    | zero => simp
    | succ k ih =>
      obtain ⟨t,q,r⟩ := ih (by omega)
      obtain ⟨u,v,w⟩ := steps k s
      have l := lower lo dp w
      rw [show T (k+1)-T 0=T k-T 0+(T (k+1)-T k) by omega,
        show Q (k+1)-Q 0=Q k-Q 0+(Q (k+1)-Q k) by omega,mul_add,mul_add]
      omega
  have r := (rank m le_rfl).2.2
  have l : b*(T m-T 0)<a*(Q m-Q 0)+b := by
    by_cases h : T m-T 0=0
    · rw [h,mul_zero];omega
    have e : 2^(T m-T 0-1)<3^(Q m-Q 0) := by
      apply Nat.lt_of_mul_lt_mul_left (a:=2)
      rw [←pow_succ', Nat.sub_add_cancel (by omega)]
      exact cap
    have f := upper hi bp e
    rw [show T m-T 0=T m-T 0-1+1 by omega,mul_add,mul_one]
    omega
  nlinarith only [Nat.mul_le_mul_left b r, Nat.mul_lt_mul_of_pos_left l dp,
    congrArg (fun x => x*(Q m-Q 0)) adj]

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestOctaveFall.lower, #[`Nat.pow_lt_pow_left,`Nat.pow_le_pow_left]),
      (`ForestOctaveFall.upper, #[`Nat.pow_lt_pow_left,`Nat.pow_le_pow_left]),
      (`ForestOctaveFall.fall, #[`ForestOctaveFall.lower,`ForestOctaveFall.upper])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end ForestOctaveFall
