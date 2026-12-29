import ForestPairFirst
import ForestPairTransport
namespace ForestPairDecode
open ForestGateFamily FloorVisits Clock24 CrossScale ForestOddTight ForestPairResult ForestPairTransport

def Diverge (x y d : ℕ) := x%2^d=y%2^d ∧ run x d%2≠run y d%2

def Readable (u p z w d : ℕ) :=
  ∃ k M : ℕ,Fits (u-d) p (p-k) M (z%3^p) (w%3^p)

theorem decode {n u p x y : ℕ} (T:u≤5*height n)
    (X:Landing (2^gate n) x (run x u) u) (Y:Landing (2^gate n) y (run y u) u)
    (E:odds x u=p) (F:odds y u=p) (P:x%2^(height n/3)=y%2^(height n/3))
    (thin:2*(2^(u-height n/3)*(5*height n+1))≤3^p) :
    (x%2^u=y%2^u ↔ run x u%3^p=run y u%3^p) ∧
    ∀ d,height n/3≤d → d<u → (Diverge x y d ↔ Readable u p (run x u) (run y u) d) := by
  have b : p≤5*height n := E ▸ (ForestGateFiber.oddCount x u).trans T
  have ex (ne : x%2^u≠y%2^u) : ∃ j,height n/3≤j ∧ j<u ∧ Diverge x y j := by
    have fail : ∃ i,i<u ∧ run x i%2≠run y i%2 := by
      by_contra! h
      exact ne (ForestMixedPrefix.converse h)
    let j := Nat.find fail
    have spec : j<u ∧ run x j%2≠run y j%2 := Nat.find_spec fail
    refine ⟨j,?_,spec.1,ForestMixedPrefix.converse ?_,spec.2⟩
    · exact le_of_not_gt fun l => spec.2 ((ForestMixedPrefix.prefix P j l.le).2 l)
    intro i I
    exact by_contra fun e => Nat.find_min fail I ⟨I.trans spec.1,e⟩
  constructor
  · refine ⟨fun h => ForestPairFirst.late h E,fun v => ?_⟩
    by_contra ne
    obtain ⟨j,J,L,R⟩ := ex ne
    exact distinct (ForestPairShell.small b J L.le thin)
      (ForestPairFirst.first T X Y E F J L R.1 R.2) v
  intro d D U
  constructor
  · intro R
    exact ⟨odds x d,1,transport (Nat.mod_mod _ _).symm (Nat.mod_mod _ _).symm
      (ForestPairFirst.first T X Y E F D U R.1 R.2)⟩
  rintro ⟨k,M,G⟩
  have g : Fits (u-d) p (p-k) M (run x u) (run y u) :=
    transport (Nat.mod_mod _ _) (Nat.mod_mod _ _) G
  have ne : x%2^u≠y%2^u := fun e =>
    distinct (ForestPairShell.small b D U.le thin) g (ForestPairFirst.late e E)
  obtain ⟨j,J,L,R⟩ := ex ne
  have eq := ForestPairClasses.identify b thin D U.le J L.le g
    (ForestPairFirst.first T X Y E F J L R.1 R.2)
  exact eq.symm ▸ R

open Lean in
run_cmd do
  let n := `ForestPairDecode.decode
  let some ci := (← getEnv).find? n | throwError "Missing theorem"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
    throwError "Unexpected axioms {axs}"
  for dep in [`ForestPairFirst.first,`ForestPairFirst.late,`ForestPairTransport.transport,
              `ForestPairTransport.distinct,`ForestPairClasses.identify,`ForestPairShell.small,
              `ForestMixedPrefix.prefix,`ForestMixedPrefix.converse,`ForestGateFiber.oddCount] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"
end ForestPairDecode
