import ForestPairSpectrum

namespace ForestPairExact
open Finset Classical ForestPairResult

theorem exactCount {s p m M z : ℕ} (h : 2*limit s m M < 3^p) :
    ((range (3^p)).filter fun w => Fits s p m M z w).card = 2*((limit s m M+1)/2) := by
  let W := (range (3^p)).filter fun w => Fits s p m M z w
  apply le_antisymm
  · have c := ForestPairResult.count (V:=W) (s:=s) (p:=p) (m:=m) (M:=M) (z:=z)
      (fun _ I => (mem_filter.mp I).2)
    have eq : W.image (fun w => w%3^p) = W := by
      calc
        _ = W.image id := image_congr fun w I => Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp I).1)
        _ = _ := image_id
    rwa [eq] at c
  let N := 3^p
  have pos : 0<N := by unfold N;positivity
  let mul : Fin N → Fin N := fun x => ⟨2^s*x.val%N,Nat.mod_lt _ pos⟩
  have inj : Function.Injective mul := by
    intro x y e
    have d : Nat.ModEq (3^p) (2^s*x.val) (2^s*y.val) := congrArg Fin.val e
    exact Fin.ext ((Nat.ModEq.cancel_left_of_coprime
      (Nat.Coprime.pow p s (by decide : Nat.Coprime 3 2)) d).eq_of_lt_of_lt x.isLt y.isLt)
  let L := (limit s m M+1)/2
  let R (i : ℕ) := if i<L then 2*i+1 else 2*(i-L)+1
  let b (i : ℕ) := if i<L then R i else N-R i
  have aux (i : ℕ) : ∃ w : Fin N,Nat.ModEq N (2^s*w.val) (2^s*z+b i) := by
    obtain ⟨w,e⟩ := Finite.surjective_of_injective inj ⟨_,Nat.mod_lt (2^s*z+b i) pos⟩
    exact ⟨w,congrArg Fin.val e⟩
  choose w e using aux
  change 2*limit s m M<N at h
  have small (i) (I : i∈range (2*L)) : 0<R i ∧ R i≤limit s m M ∧ R i%2=1 := by
    have := mem_range.mp I
    unfold R
    unfold L at *
    split <;> omega
  have low (i) (I : i∈range (2*L)) : b i<N := by
    have := small i I
    unfold b
    split <;> omega
  change 2*L≤W.card
  rw [←card_range (2*L)]
  apply card_le_card_of_injOn (fun i => (w i).val)
  · intro i I
    obtain ⟨P,H,O⟩ := small i I
    refine mem_filter.mpr ⟨mem_range.mpr (w i).isLt,R i,O,?_,?_⟩
    · unfold limit at H
      omega
    have d := e i
    unfold b at d
    split at d
    · exact Or.inr d
    left
    have q := d.add_right (R i)
    rw [add_assoc,Nat.sub_add_cancel (show R i≤N by omega)] at q
    exact (q.trans (show Nat.ModEq N (2^s*z+N) (2^s*z) from Nat.add_mod_right _ _)).symm
  intro i I j J E
  change (w i).val=(w j).val at E
  have d := e i
  rw [E] at d
  have q := (Nat.ModEq.add_left_cancel (Nat.ModEq.refl _) (d.symm.trans (e j))).eq_of_lt_of_lt
    (low i I) (low j J)
  have a := small i I
  have c := small j J
  unfold b at q
  unfold R at a c q
  split_ifs at a c q <;> omega

open Lean in
run_cmd do
  let n := `ForestPairExact.exactCount
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in #[`ForestPairResult.count,`Finite.surjective_of_injective,`Finset.card_le_card_of_injOn,
      `Nat.ModEq.cancel_left_of_coprime,`Nat.ModEq.add_left_cancel] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"
end ForestPairExact
