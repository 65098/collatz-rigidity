import ForestOctaveRank
import ForestOctaveFall
namespace ForestOctaveChain
open ForestGateFamily GuardDualTable GuardDualFuture StripPoolAfter StripNearTest
open FloorVisits CrossScale Clock24 Finset GuardLinkTopWindow GuardLinkTopPair GuardLinkTopSlope

theorem reduce {q p t u : ℕ} (h : q≤p) (k : t≤u) :
    (3^q*2^u < 3^p*2^t ↔ 2^(u-t)<3^(p-q)) ∧
    (3^p*2^t < 3^q*2^u ↔ 3^(p-q)<2^(u-t)) := by
  have a : 3^q*2^u = 2^(u-t)*(3^q*2^t) := by
    rw [mul_left_comm,←pow_add,Nat.sub_add_cancel k]
  have b : 3^p*2^t = 3^(p-q)*(3^q*2^t) := by
    rw [←mul_assoc,←pow_add,Nat.sub_add_cancel h]
  have pos : 0<3^q*2^t := by positivity
  rw [a,b,mul_lt_mul_iff_left₀ pos,mul_lt_mul_iff_left₀ pos]
  exact ⟨Iff.rfl,Iff.rfl⟩

theorem chain {n m a b c d : ℕ} (A : 2^128≤n) (x z t l : ℕ → ℕ)
    (hi : 3^b≤2^a) (lo : 2^c≤3^d) (bp : 0<b) (dp : 0<d) (adj : a*d=b*c+1)
    (land : ∀ i≤m, Landing (2^height n) (x i) (z i) (t i) ∧ t i≤M n ∧
      z i∈shell n ∧ z i+margin n<2^height n)
    (near : ∀ i≤m,∀ j≤m, Close (GuardLinkTopWindow.K n) (2^l i*x i) (2^l j*x j))
    (sep : ∀ i<m,Strong n (z i) (z (i+1)))
    (clock : ∀ i<m,t i+l i<t (i+1)+l (i+1)) :
    let D := odds (x m) (t m)-odds (x 0) (t 0)
    ((∀ i<m,z i<z (i+1)) → d*m<D+b*d) ∧
    ((∀ i<m,z (i+1)<z i) → b*m<D+b*d) := by
  intro D
  let Q := fun i => odds (x i) (t i)
  let T := fun i => t i+l i
  have step (i) (I : i<m) : T i≤T (i+1) ∧ Q i≤Q (i+1) ∧
      (z i<z (i+1) → 2^(T (i+1)-T i)<3^(Q (i+1)-Q i)) ∧
      (z (i+1)<z i → 3^(Q (i+1)-Q i)<2^(T (i+1)-T i)) := by
    obtain ⟨L,r,Z,f⟩ := land i I.le
    obtain ⟨R,s,V,g⟩ := land (i+1) I
    have k := (clock i I).le
    have h := (increasing A V f R L s (near _ I _ I.le) (clock i I)).le
    obtain ⟨u,v⟩ := reduce h k
    exact ⟨k,h,fun w => u.mp ((order A (sep i I) L R r s (near _ I.le _ I)).mp w),
      fun w => v.mp ((order A (StripPoolAfter.symm (sep i I)) R L s r (near _ I _ I.le)).mp w)⟩
  have mon (i) (I : i≤m) : T 0≤T i ∧ Q 0≤Q i := by
    induction i with
    | zero => exact ⟨le_rfl,le_rfl⟩
    | succ i ih =>
      obtain ⟨r,s⟩ := ih (by omega)
      exact ⟨r.trans (step i I).1,s.trans (step i I).2.1⟩
  obtain ⟨L,r,Z,f⟩ := land 0 (Nat.zero_le _)
  obtain ⟨R,s,V,g⟩ := land m le_rfl
  have w : band (T 0) (Q 0) (T m) (Q m) :=
    ⟨bound A V f R L s (near _ le_rfl _ (Nat.zero_le _)),
     bound A Z g L R r (near _ (Nat.zero_le _) _ le_rfl)⟩
  obtain ⟨e,j⟩ := gap w (mon m le_rfl).1 (mon m le_rfl).2
  exact ⟨fun u => ForestOctaveRank.rise T Q hi lo bp dp adj
    (fun i I => ⟨(step i I).1,(step i I).2.1,(step i I).2.2.1 (u i I)⟩) j,
    fun u => ForestOctaveFall.fall T Q hi lo bp dp adj
    (fun i I => ⟨(step i I).1,(step i I).2.1,(step i I).2.2.2 (u i I)⟩) e⟩

open Lean in
run_cmd do
  for (n, deps) in #[
      (`ForestOctaveChain.reduce, #[`Nat.sub_add_cancel, `mul_lt_mul_iff_left₀]),
      (`ForestOctaveChain.chain, #[`ForestOctaveChain.reduce, `ForestOctaveRank.rise, `ForestOctaveFall.fall,
        ``increasing, `GuardLinkTopSlope.order, `GuardLinkTopSlope.bound, `GuardLinkTopSlope.gap])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestOctaveChain
