import PaperEnergyGroup
import PaperTripleOffset

namespace PaperEnergy
open Finset PaperTriple

def energy3 (S : Finset ℕ) := mixed S S S

def perms (a b c : ℕ) : Finset Triple :=
  {(a,b,c),(a,c,b),(b,a,c),(b,c,a),(c,a,b),(c,b,a)}

theorem size (a b c : ℕ) : (perms a b c).card ≤ 6 := by
  unfold perms
  apply le_trans (card_insert_le ..)
  apply Nat.succ_le_succ
  apply le_trans (card_insert_le ..)
  apply Nat.succ_le_succ
  apply le_trans (card_insert_le ..)
  apply Nat.succ_le_succ
  apply le_trans (card_insert_le ..)
  apply Nat.succ_le_succ
  apply le_trans (card_insert_le ..)
  simp

theorem inside {a b c d e f : ℕ} (h : Match a b c d e f) :
    (d,e,f) ∈ perms a b c := by
  simp only [perms,mem_insert,mem_singleton,Prod.mk.injEq]
  rcases h with ⟨rfl,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ |
      ⟨rfl,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ | ⟨rfl,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ <;> simp

theorem local_bound {S : Finset ℕ}
    (h : ∀ {a b c d e f : ℕ}, a ∈ S → b ∈ S → c ∈ S → d ∈ S → e ∈ S → f ∈ S →
      a*b*c = d*e*f → Match a b c d e f) : energy3 S ≤ 6*S.card^3 := by
  unfold energy3 mixed pairs
  rw [sum_product]
  apply le_trans (b:=∑ _ ∈ S ×ˢ S ×ˢ S, (6:ℕ))
  · apply sum_le_sum
    rintro ⟨a,b,c⟩ ha
    rw [sum_boole,Nat.cast_id]
    apply le_trans _ (size a b c)
    apply card_le_card
    rintro ⟨d,e,f⟩ hd
    simp only [mem_filter,mem_product] at ha hd
    exact inside (h ha.1 ha.2.1 ha.2.2 hd.1.1 hd.1.2.1 hd.1.2.2 hd.2)
  · simp [card_product]; exact le_of_eq (by ring)

theorem grouped3 {m : ℕ} (S : Finset ℕ) (color : ℕ → Fin m) (p : Pos S)
    (h : ∀ i, let T := block S color i
              ∀ {a b c d e f : ℕ}, a ∈ T → b ∈ T → c ∈ T → d ∈ T → e ∈ T → f ∈ T →
                a*b*c = d*e*f → Match a b c d e f) :
    energy3 S ≤ 6*m^3*S.card^3 := grouped S color p fun i => local_bound (h i)

end PaperEnergy
#print axioms PaperEnergy.grouped3
