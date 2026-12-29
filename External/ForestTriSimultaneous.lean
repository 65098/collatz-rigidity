import ForestTriShared
import ForestTriHeavy
import ForestTriColor
import ForestTriGroup

namespace ForestTriSimultaneous
open ForestGateFamily ForestOddTight ForestTriShared ForestTriTwinHit Clock24 CrossScale Finset

def Layer (n t:ℕ) (V:Finset ℕ) (f:ℕ→ℕ) (X:Fin 4→ℕ→ℕ) (i k:Fin 4) (q j:ℕ) :=
  height n/50<j ∧ j<height n/5 ∧
  ∃ W⊆V,2^(14*height n/100)<W.card ∧
    (∀ v∈W,∀ w∈V,f w%3^(j+1)=f v%3^(j+1) ↔ w∈W) ∧
    ∀ v∈W,alt f q j v ∧ change (X i) q j t v ∧ change (X k) q j t v

def Rich (n t:ℕ) (V:Finset ℕ) (f:ℕ→ℕ) (X:Fin 4→ℕ→ℕ) :=
  ∃ i k:Fin 4,i≠k ∧ ∃ K⊆V,2^(gate n-186*height n/1000000)<K.card ∧
    ∀ q∈K,∃ J:Finset ℕ,height n/100≤J.card ∧ ∀ j∈J,Layer n t V f X i k q j

theorem rich {n t p:ℕ} {V:Finset ℕ} {f:ℕ→ℕ} (X:Fin 4→ℕ→ℕ) (z:Fin 4→ℕ)
    (h:2^128≤n) (B:2^(gate n-183*height n/1000000)<V.card) (I:Set.InjOn f V)
    (H:∀ q∈V,f q<2^gate n) (P:height n/5≤p)
    (A:∀ i,∀ w∈V,run (X i w) t=f w+z i ∧ odds (X i w) t=p) : Rich n t V f X := by
  obtain ⟨S,D,b,M⟩ := ForestTriHeavy.heavy h B f
  obtain ⟨U,u,G,R⟩ := ForestTriRich.rich h b (I.mono D) (fun q Q=>H q (D Q))
  let C := fun i k q => ∃ J:Finset ℕ,height n/100≤J.card ∧ ∀ j∈J,Layer n t V f X i k q j
  have each (q) (Q:q∈U) : ∃ i k:Fin 4,i≠k ∧ C i k q := by
    have L := ForestTriColor.trim h (R q Q)
    have step (j) (Y:j∈((range (height n/5)).filter fun j=>
        ForestTriTreeWeight.full (S.image f) j (f q)).filter fun j=>height n/50<j) :
        ∃ i k:Fin 4,i≠k ∧ Layer n t V f X i k q j := by
      obtain ⟨a,y⟩ := mem_filter.mp Y
      obtain ⟨r,F⟩ := mem_filter.mp a
      have low := mem_range.mp r
      choose w ws wa wc using fun i:Fin 4 => ForestTriShared.shared (u Q) D F (A i) (low.trans_le P)
      obtain ⟨i,k,N,E⟩ := ForestTriTwinHit.twin w wa
      refine ⟨i,k,N,y,low,_,filter_subset _ V,ForestTriGroup.mass h low (M _ (ws i) j low),?_,?_⟩
      · intro v Vv b Bb
        constructor
        · intro eq
          exact mem_filter.mpr ⟨Bb,eq.trans (mem_filter.mp Vv).2⟩
        intro Wb
        exact (mem_filter.mp Wb).2.trans (mem_filter.mp Vv).2.symm
      intro v W
      obtain ⟨Z,e⟩ := mem_filter.mp W
      have m := Nat.mod_mod_of_dvd (f v) (pow_dvd_pow 3 (Nat.le_succ j))
      rw [e,Nat.mod_mod_of_dvd _ (pow_dvd_pow 3 (Nat.le_succ j))] at m
      exact ⟨⟨m.symm.trans (wa i).1,e ▸ (wa i).2⟩,wc i v Z e,wc k v Z (e.trans E)⟩
    obtain ⟨i,k,N,J,j,many,g⟩ := ForestTriColor.choosePair h L step
    exact ⟨i,k,N,J,many,g⟩
  obtain ⟨i,k,N,K,s,T,Y⟩ := ForestTriGroup.group h G each
  exact ⟨i,k,N,K,fun _ Q => D (u (s Q)),T,Y⟩

open Lean in
run_cmd do
  let n := `ForestTriSimultaneous.rich
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in #[`ForestTriHeavy.heavy,`ForestTriRich.rich,`ForestTriColor.trim,`ForestTriShared.shared,
      `ForestTriTwinHit.twin,`ForestTriGroup.mass,`ForestTriColor.choosePair,`ForestTriGroup.group] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"
end ForestTriSimultaneous
