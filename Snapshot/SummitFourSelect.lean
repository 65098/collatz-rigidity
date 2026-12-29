-- Lean 4.19 / 4.30-rc2. No dependency on either SummitDistinct.
import SummitOutletUnique
namespace SummitFourSelect
open SummitOutlet SummitSix SummitSixLoss GuardSummit SummitTripleFailure
def skipAt (t i : Nat) := if i<t then i else i+1
theorem skipInj {t i j : Nat} (p : skipAt t i=skipAt t j) : i=j := by
  unfold skipAt at p
  split at p <;> split at p <;> omega

theorem group (k : Nat) :
    ∃ E : Fin 4 → Nat, (∀ i j, E i=E j → i=j) ∧
      ∀ i, Group k (E i) ∧ ∃ a, Family a (E i) ∧ Fails a (E i) ∧ Falls a (E i) 34 := by
  obtain ⟨u,v,h⟩ := SummitOutlet.four k
  let x := (u-idx k)/2
  let y := (v-idx k)/2
  let f := fun i : Fin 4 => skipAt (max x y) (skipAt (min x y) i.val)
  refine ⟨fun i => idx k+2*f i,?_,?_⟩
  · intro i j p
    change idx k+2*f i=idx k+2*f j at p
    have e : f i=f j := by omega
    exact Fin.ext (skipInj (skipInj e))
  intro i
  have b : f i<6 ∧ f i≠x ∧ f i≠y := by
    unfold f skipAt
    split <;> split <;> omega
  have q : Group k (idx k+2*f i) := ⟨_,b.1,rfl⟩
  exact ⟨q,h (idx k+2*f i) q (fun e => b.2.1 (by unfold x;rw [← e];omega)) (fun e => b.2.2 (by unfold y;rw [← e];omega))⟩

theorem sequence :
    ∃ A E : Nat → Fin 4 → Nat,
      (∀ k i, Group k (E k i) ∧ Family (A k i) (E k i) ∧ Fails (A k i) (E k i) ∧
        Falls (A k i) (E k i) 34) ∧
      ∀ k l i j, A k i=A l j → k=l ∧ i=j := by
  let E := fun k => Classical.choose (group k)
  let A := fun k i => Classical.choose (((Classical.choose_spec (group k)).2 i).2)
  have h (k i) : Group k (E k i) ∧ Family (A k i) (E k i) ∧ Fails (A k i) (E k i) ∧
      Falls (A k i) (E k i) 34 :=
    ⟨((Classical.choose_spec (group k)).2 i).1,
      Classical.choose_spec (((Classical.choose_spec (group k)).2 i).2)⟩
  refine ⟨A,E,h,?_⟩
  intro k l i j eq
  obtain ⟨p,f,_,x⟩ := h k i
  obtain ⟨q,g,_,y⟩ := h l j
  obtain ⟨rfl,e⟩ := separate p q f g x y eq
  exact ⟨rfl,(Classical.choose_spec (group k)).1 i j e⟩
#print axioms sequence
end SummitFourSelect
