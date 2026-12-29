import ForestDeltaStride
import ForestDeltaSelect
import ForestDeltaRise
import ForestDeltaSlope

namespace ForestDeltaBlock
open ForestGateFamily ForestOddTight Finset Clock24 FloorVisits ForestDeltaWidth

theorem block {n x k t p : ℕ} {A:Finset ℕ} {f:ℕ→ℕ} (h:2^128≤n) (X:x<2*3^k)
    (T:t≤5*height n) (P:0<t) (B:2^(gate n-89*height n/1000000)<A.card)
    (H:∀ q∈A,q<2^gate n ∧ Landing (2^gate n) (x+3^k*q) (f q) t ∧ odds (x+3^k*q) t=p) :
    ∃ e<2^(90*height n/1000000),100*height n<e ∧ ∃ z:ℕ,e≤16*z ∧
      ∃ W⊆A,2^(gate n-181*height n/1000000)<W.card ∧ ∀ q∈W,q+e∈A ∧ f (q+e)=f q+z := by
  obtain ⟨e,D,E,b⟩ := ForestDeltaStride.stride h (fun q Q => (H q Q).1) B
  obtain ⟨i,I⟩ := card_pos.mp ((Nat.two_pow_pos _).trans B)
  obtain ⟨u,l,o⟩ := H i I
  have s := ForestDeltaSlope.slope h X u T P l o
  have g := (ForestGateFiber.oddCount (x+3^k*i) t).trans T
  rw [o] at g
  let V := A.filter fun q=>q+e∈A
  have d (q) (Q:q∈V) (v) (R:v∈V) : 3*(delta f e q-delta f e v)≤2*(p:ℤ) := by
    obtain ⟨a,c⟩ := mem_filter.mp Q
    obtain ⟨w,y⟩ := mem_filter.mp R
    apply width (a:=gate n) (x:=x) (k:=k) (t:=t)
    intro j J
    apply (H j _).2
    simp only [mem_insert,mem_singleton] at J
    rcases J with rfl|rfl|rfl|rfl <;> assumption
  obtain ⟨W,M,L,z,G⟩ := ForestDeltaSelect.select h g b (delta f e) d
  obtain ⟨q,Q⟩ := card_pos.mp ((Nat.two_pow_pos _).trans L)
  obtain ⟨a,c⟩ := mem_filter.mp (M Q)
  have r := ForestDeltaRise.rise (a:=gate n) (x:=x) (f:=f) (q:=q) (e:=e) s (by omega)
    (by
      intro j J
      simp only [mem_insert,mem_singleton] at J
      rcases J with rfl|rfl
      · exact (H _ a).2
      · exact (H _ c).2)
  rw [G q Q] at r
  refine ⟨e,D,E,z.toNat,by omega,W,M.trans (filter_subset ..),L,?_⟩
  intro j J
  have v := G j J
  unfold delta at v
  exact ⟨(mem_filter.mp (M J)).2,by omega⟩

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestDeltaBlock.block, #[`ForestDeltaStride.stride,`ForestDeltaSelect.select,
        `ForestDeltaWidth.width,`ForestDeltaRise.rise,`ForestDeltaSlope.slope])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestDeltaBlock
