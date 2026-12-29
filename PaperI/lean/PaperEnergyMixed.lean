import PaperEnergy

/-! Finite Cauchy–Schwarz on the rational ratios ac/a' and b'c'/b. -/
namespace PaperEnergy
open Finset
abbrev Triple := ℕ × ℕ × ℕ
def prod3 (t : Triple) : ℕ := t.1 * t.2.1 * t.2.2

def pairs {α β : Type} [DecidableEq β] (A B : Finset α) (f : α → β) : ℕ :=
  ∑ p ∈ A ×ˢ B, if f p.1 = f p.2 then 1 else 0

def count {α β : Type} [DecidableEq β] (f : α → β) (A : Finset α) (i : β) : ℕ :=
  ((A.filter fun a => f a = i)).card

theorem regroup {α β : Type} [DecidableEq β] {A B : Finset α} {I : Finset β}
    {f : α → β} (h : ∀ a ∈ A, f a ∈ I) :
    pairs A B f = ∑ i ∈ I, count f A i * count f B i := by
  rw [pairs, sum_product]
  simp only [sum_boole, Nat.cast_id]
  rw [← sum_fiberwise_of_maps_to h]
  refine sum_congr rfl fun i _ => ?_
  trans ∑ _a ∈ A with f _a = i, count f B i
  · exact sum_congr rfl fun a ha => by simp only [(mem_filter.mp ha).2, count, eq_comm]
  simp [count]

theorem cauchy {α β : Type} [DecidableEq β] (A B : Finset α) (f : α → β) :
    (pairs A B f)^2 ≤ pairs A A f * pairs B B f := by
  let I := A.image f ∪ B.image f
  have p : ∀ a ∈ A, f a ∈ I := fun a ha => mem_union_left _ (mem_image_of_mem f ha)
  have q : ∀ b ∈ B, f b ∈ I := fun b hb => mem_union_right _ (mem_image_of_mem f hb)
  rw [regroup p,regroup p,regroup q]
  simpa only [sq] using sum_mul_sq_le_sq_mul_sq I (count f A) (count f B)

def mixed (A B C : Finset ℕ) := pairs (A ×ˢ B ×ˢ C) (A ×ˢ B ×ˢ C) prod3

def ratio (t : Triple) : ℚ := (t.1:ℚ)*t.2.2/t.2.1

def Pos (A : Finset ℕ) : Prop := ∀ a ∈ A, 0 < a

theorem ratios {A B : Finset ℕ} (C : Finset ℕ) (p : Pos A) (q : Pos B) :
    mixed A B C = pairs (A ×ˢ A ×ˢ C) (B ×ˢ B ×ˢ C) ratio := by
  unfold mixed pairs
  refine sum_bij'
    (fun ⟨⟨a,b,c⟩,⟨d,e,f⟩⟩ _ => ((a,d,c),(e,b,f)))
    (fun ⟨⟨a,d,c⟩,⟨e,b,f⟩⟩ _ => ((a,b,c),(d,e,f))) ?_ ?_ ?_ ?_ ?_
  · simp only [mem_product]; tauto
  · simp only [mem_product]; tauto
  · rintro ⟨⟨a,b,c⟩,⟨d,e,f⟩⟩ _; rfl
  · rintro ⟨⟨a,b,c⟩,⟨d,e,f⟩⟩ _; rfl
  · rintro ⟨⟨a,b,c⟩,⟨d,e,f⟩⟩ h
    simp only [mem_product] at h
    have hd : (d:ℚ) ≠ 0 := by exact_mod_cast (p d h.2.1).ne'
    have hb : (b:ℚ) ≠ 0 := by exact_mod_cast (q b h.1.2.1).ne'
    simp only [prod3, ratio, div_eq_div_iff hd hb]
    norm_cast
    simp only [mul_comm,mul_left_comm]

theorem swap (A B C : Finset ℕ) : mixed A B C = mixed A C B := by
  unfold mixed pairs
  refine sum_bij'
    (fun ⟨⟨a,b,c⟩,⟨d,e,f⟩⟩ _ => ((a,c,b),(d,f,e)))
    (fun ⟨⟨a,c,b⟩,⟨d,f,e⟩⟩ _ => ((a,b,c),(d,e,f))) ?_ ?_ ?_ ?_ ?_
  · simp only [mem_product]; tauto
  · simp only [mem_product]; tauto
  · rintro ⟨⟨a,b,c⟩,⟨d,e,f⟩⟩ _; rfl
  · rintro ⟨⟨a,b,c⟩,⟨d,e,f⟩⟩ _; rfl
  · rintro ⟨⟨a,b,c⟩,⟨d,e,f⟩⟩ _
    simp only [prod3, mul_right_comm]
    rfl

theorem cs {A B : Finset ℕ} (p : Pos A) (q : Pos B) (C : Finset ℕ) :
    mixed A B C ^ 2 ≤ mixed A A C * mixed B B C := by
  rw [ratios C p q, ratios C p p, ratios C q q]
  exact cauchy _ _ _

theorem repeated {A C : Finset ℕ} (p : Pos A) (r : Pos C) :
    mixed A A C ^ 3 ≤ (mixed A A A)^2 * mixed C C C := by
  have h : mixed A A C ^ 2 ≤ mixed A A A * mixed C C A := by
    rw [swap A A C]; exact cs p r A
  have g : mixed C C A ^ 2 ≤ mixed C C C * mixed A A C := by
    rw [swap C C A]; exact cs r p C
  by_cases z : mixed A A C = 0
  · simp [z]
  apply Nat.le_of_mul_le_mul_right _ (Nat.pos_of_ne_zero z)
  calc
    _ = (mixed A A C ^ 2)^2 := by ring
    _ ≤ (mixed A A A * mixed C C A)^2 := Nat.pow_le_pow_left h 2
    _ = (mixed A A A)^2 * (mixed C C A)^2 := mul_pow _ _ _
    _ ≤ _ := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ g

theorem mixed_bound {A B C : Finset ℕ} (p : Pos A) (q : Pos B) (r : Pos C)
    (a : mixed A A A ≤ 6 * A.card^3) (b : mixed B B B ≤ 6 * B.card^3)
    (c : mixed C C C ≤ 6 * C.card^3) :
    mixed A B C ≤ 6 * A.card * B.card * C.card := by
  apply (Nat.pow_le_pow_iff_left (by decide : 6 ≠ 0)).mp
  calc
    _ = (mixed A B C ^ 2)^3 := by ring
    _ ≤ (mixed A A C * mixed B B C)^3 := Nat.pow_le_pow_left (cs p q C) 3
    _ = mixed A A C^3 * mixed B B C^3 := mul_pow _ _ _
    _ ≤ ((mixed A A A)^2 * mixed C C C) * ((mixed B B B)^2 * mixed C C C) :=
      Nat.mul_le_mul (repeated p r) (repeated q r)
    _ ≤ ((6*A.card^3)^2 * (6*C.card^3)) * ((6*B.card^3)^2 * (6*C.card^3)) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left a 2) c)
        (Nat.mul_le_mul (Nat.pow_le_pow_left b 2) c)
    _ = _ := by ring
end PaperEnergy
#print axioms PaperEnergy.mixed_bound
