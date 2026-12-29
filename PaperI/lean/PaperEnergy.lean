import TreeSidon

/-! Ordered product collisions, with repetitions and the full diagonal. -/
namespace PaperEnergy
open Finset

def energy (S : Finset ℕ) : ℕ :=
  ∑ a ∈ S, ∑ b ∈ S, ((S ×ˢ S).filter fun u => a*b = u.1*u.2).card

theorem fiber {S : Finset ℕ} (h : TreeSidon.Sidon (· ∈ S)) {a b : ℕ} (p : a ∈ S) (q : b ∈ S) :
    ((S ×ˢ S).filter fun u => a*b = u.1*u.2) = {(a,b), (b,a)} := by
  ext ⟨c,d⟩
  simp only [mem_filter, mem_product, mem_insert, mem_singleton]
  constructor
  · rintro ⟨⟨r,s⟩,e⟩
    rcases h p q r s e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp
  · rintro (e | e) <;> cases e <;> simp [p,q,mul_comm]

theorem exact_add {S : Finset ℕ} (h : TreeSidon.Sidon (· ∈ S)) :
    energy S + S.card = 2*S.card^2 := by
  have row (a : ℕ) (p : a ∈ S) :
      (∑ b ∈ S, ((S ×ˢ S).filter fun u => a*b = u.1*u.2).card) + 1 = S.card * 2 := by
    rw [show 1 = ∑ b ∈ S, if a=b then 1 else 0 from by simp [p], ← sum_add_distrib]
    trans ∑ _b ∈ S, 2
    · apply sum_congr rfl
      intro b q
      rw [fiber h p q]
      by_cases e : a=b
      · subst b; simp
      · rw [card_insert_of_notMem (by simp [e])]
        simp [e]
    simp
  unfold energy
  calc
    _ = (∑ a ∈ S, ((∑ b ∈ S, ((S ×ˢ S).filter fun u => a*b = u.1*u.2).card) + 1)) := by
      simp [sum_add_distrib]
    _ = ∑ _a ∈ S, S.card * 2 := sum_congr rfl row
    _ = _ := by simp; ring

theorem exact_formula {S : Finset ℕ} (h : TreeSidon.Sidon (· ∈ S)) :
    energy S = 2*S.card^2 - S.card := Nat.eq_sub_of_add_eq (exact_add h)

end PaperEnergy
#print axioms PaperEnergy.exact_formula
