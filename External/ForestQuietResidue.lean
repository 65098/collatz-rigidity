import ForestQuietForced
namespace ForestQuietResidue
open ForestPoolPairs GuardLinkPoolPhase IslandPortRatioPoolWord IslandPortRatioPalette
open IslandPortRatioRelay IslandPortRatioPoolMatch Finset

theorem inject {n : ℕ} (P : Pair n) (j : Col n) (b : Bool)
    (h : 2^GuardPackShape.base n ≤ GuardLinkPoolPhase.m P j b)
    (p : real P) {x y : ℕ} (s : x∈rows P) (t : y∈rows P)
    (e : rem0 P j b x=rem0 P j b y) : word (atRow P x)=word (atRow P y) := by
  have cop : Nat.Coprime (m P j b) (a P j b) := by
    unfold m a den mult
    split <;> exact Nat.Coprime.pow _ _ (by decide : Nat.Coprime 2 3)
  have z : Nat.ModEq (m P j b) (baseX P x) (baseX P y) :=
    Nat.ModEq.add_right_cancel' (flag P j b) (Nat.ModEq.cancel_left_of_coprime cop e)
  have bound (i) : baseX P i < m P j b :=
    lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) h
  have eq := z.eq_of_lt_of_lt (bound x) (bound y)
  let c := (P.D P.v).c
  have f : value P c true x = value P c true y := by
    rw [formula p s,formula p t,eq]
  have g := p.1.2.2.2.2.2.2.1 P.v p.2.2
  have inj := (ForestCoreSync.matching g.1.1.1.1.1.1.1.1 c c).2
  have xy : x=y := inj (mem_erase.mp s).2 (mem_erase.mp t).2 f
  rw [xy]

open Lean in
run_cmd do
  let n := `ForestQuietResidue.inject
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext,`Classical.choice,`Quot.sound].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in #[`Nat.ModEq.cancel_left_of_coprime,`GuardLinkPoolPhase.formula,`ForestCoreSync.matching] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"
end ForestQuietResidue
