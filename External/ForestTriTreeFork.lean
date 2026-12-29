import ForestTriEscape
import ForestTriLength

namespace ForestTriTreeFork
open Clock24 CrossScale ForestTriUnit ForestTriTreeWeight

def Fork (W:Finset ℕ) (f X:ℕ→ℕ) (q j z t:ℕ) :=
  ∃ w:Fin 490→ℕ,Function.Injective w ∧ ∀ r:Fin 490, w r∈W ∧
    f (w r)%3^(j+r.val)=f q%3^(j+r.val) ∧ f (w r)%3^(j+r.val+1)≠f q%3^(j+r.val+1) ∧
    ∃ i≤t,0<odds (X q) i ∧ odds (run (X q) i) (t-i)=j+r.val ∧
      (f (w r)+z)%3^(j+r.val+1)=forbidden (t-i) (j+r.val) (run (X q) i%2^(t-i)) ∧
      run (X (w r)) i%2^(t-i)≠run (X q) i%2^(t-i)

theorem fork {W:Finset ℕ} {f X:ℕ→ℕ} {q j z t p:ℕ} (Q:q∈W)
    (H:∀ r<490,full (W.image f) (j+r) (f q))
    (A:∀ w∈W,run (X w) t=f w+z ∧ odds (X w) t=p) (L:j+490≤p) :
    Fork W f X q j z t := by
  have step (r:Fin 490) : ∃ w∈W, f w%3^(j+r.val)=f q%3^(j+r.val) ∧
      f w%3^(j+r.val+1)≠f q%3^(j+r.val+1) ∧
      ∃ i≤t,0<odds (X q) i ∧ odds (run (X q) i) (t-i)=j+r.val ∧
        (f w+z)%3^(j+r.val+1)=forbidden (t-i) (j+r.val) (run (X q) i%2^(t-i)) ∧
        run (X w) i%2^(t-i)≠run (X q) i%2^(t-i) := by
    have d : j+r.val<odds (X q) t := by rw [(A q Q).2];omega
    obtain ⟨i,I,O,J⟩ := ForestTriLength.cut d
    obtain ⟨w,U,E,B,C,D⟩ := ForestTriEscape.escape Q (H _ r.isLt) A i I O J
    exact ⟨w,U,B,C,i,I,O,J,E,D⟩
  choose w B using step
  refine ⟨w,?_,B⟩
  have ne (r s:Fin 490) (l:r.val<s.val) : w r≠w s := by
    intro e
    apply (B r).2.2.1
    rw [e]
    exact (show Nat.ModEq (3^(j+s.val)) (f (w s)) (f q) from (B s).2.1).of_dvd
      (pow_dvd_pow 3 (by omega))
  intro r s e
  apply Fin.ext
  exact le_antisymm (le_of_not_gt fun g => ne s r g e.symm) (le_of_not_gt fun g => ne r s g e)

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestTriTreeFork.fork, #[`ForestTriLength.cut,`ForestTriEscape.escape,`Nat.ModEq.of_dvd])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestTriTreeFork
