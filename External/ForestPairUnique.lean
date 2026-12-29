import ForestPairSpectrum

namespace ForestPairUnique
open ForestGateFamily

def Signed (p a b e : ℕ) := Nat.ModEq (3^p) a (b+e) ∨ Nat.ModEq (3^p) b (a+e)

theorem unique {p a b e f : ℕ} (h : Signed p a b e) (g : Signed p a b f)
    (s:e+f<3^p) : e=f := by
  have same {a b : ℕ} (u : Nat.ModEq (3^p) a (b+e)) (v : Nat.ModEq (3^p) a (b+f)) :
      e=f := by
    have w : e%3^p=f%3^p := Nat.ModEq.add_left_cancel' b (u.symm.trans v)
    rwa [Nat.mod_eq_of_lt (show e<3^p by omega),Nat.mod_eq_of_lt (show f<3^p by omega)] at w
  have opp {a b : ℕ} (u : Nat.ModEq (3^p) a (b+e)) (v : Nat.ModEq (3^p) b (a+f)) :
      e=f := by
    have w := u.add v
    rw [show b+e+(a+f)=a+b+(e+f) by omega] at w
    have w' : Nat.ModEq (3^p) (a+b+0) (a+b+(e+f)) := by simpa using w
    have q : 0%3^p=(e+f)%3^p := Nat.ModEq.add_left_cancel' (a+b) w'
    rw [Nat.zero_mod,Nat.mod_eq_of_lt s] at q
    omega
  rcases h with h|h <;> rcases g with g|g
  · exact same h g
  · exact opp h g
  · exact opp h g
  · exact same h g

theorem clock {r d j e f : ℕ} (l:r≤d) (m:r≤j) (o:e%2=1) (v:f%2=1)
    (h:2^(d-r)*e=2^(j-r)*f) : d=j ∧ e=f := by
  have cmp {a b x y : ℕ} (p : x%2=1) (t : 2^a*x=2^b*y) : b≤a := by
    by_contra! lt
    obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le (show a+1≤b from lt)
    rw [add_assoc,pow_add,mul_assoc] at t
    have w := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos a) t
    rw [pow_add,pow_one,mul_assoc] at w
    omega
  have eq : d=j := by have := cmp o h; have := cmp v h.symm; omega
  subst j
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) h⟩

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestPairUnique.unique, #[`Nat.ModEq.add_left_cancel',`Nat.ModEq.add]),
      (`ForestPairUnique.clock, #[`Nat.eq_of_mul_eq_mul_left,`Nat.two_pow_pos])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestPairUnique
