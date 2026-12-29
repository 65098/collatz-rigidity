import FloorReturn
import FloorPeak

/-! Within a single shell, split shortcut clocks into eight bands,
then by their residue modulo the return exclusion time. -/
namespace FloorReturn
open Finset Q3ShellCount CrossScale
noncomputable section

variable {A : Finset ℕ} {t : ℕ → ℕ} {h u z : ℕ}

theorem band (l : 0<u) (r : 4≤z)
    (a : ∀ b ∈ A, b ∈ box h ∧ b ∉ bad h u ∧ b%2=1 ∧ b%3≠0 ∧
      run b (t b)=z ∧ FloorWord.peak b (t b)) (e : ∀ b ∈ A, t b ≤ 8*h) :
    (A.card:ℝ)*z ≤ 32*RecordAntichain.C*u*2^h := by
  let key := fun b => (t b / (h+1),t b % u)
  let P := range 8 ×ˢ range u
  have m : Set.MapsTo key A P := by
    intro b hb
    apply mem_product.mpr
    have s := e b hb
    exact ⟨mem_range.mpr ((Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).mpr (by omega)),
      mem_range.mpr (Nat.mod_lt _ l)⟩
  rw [card_eq_sum_card_fiberwise m,Nat.cast_sum,sum_mul]
  apply le_trans (b:=∑ _k ∈ P, 4*RecordAntichain.C*(↑(2^h:ℕ):ℝ))
  · apply sum_le_sum
    rintro ⟨j,d⟩ _
    apply FloorWord.card (t:=t) r
    · apply separated (s:=(h+1)*j) (d:=d) (h:=h) (u:=u)
      intro b hb
      obtain ⟨p,q⟩ := mem_filter.mp hb
      obtain ⟨v,w⟩ := Prod.mk.inj q
      have k := Nat.div_add_mod (t b) (h+1)
      have f := Nat.mod_lt (t b) (show 0<h+1 by omega)
      rw [v] at k
      exact ⟨(a b p).1,(a b p).2.1,by omega,by omega,w⟩
    · exact fun b hb => (a b (mem_filter.mp hb).1).2.2
    · intro b hb
      rw [←pow_succ']
      exact (mem_Ico.mp (a b (mem_filter.mp hb).1).1).2
  rw [sum_const,nsmul_eq_mul,show P.card = 8*u by simp [P]]
  push_cast
  exact le_of_eq (by ring)

theorem card (l : 0<u) (r : 4≤z)
    (a : ∀ b ∈ A, b ∈ box h ∧ b ∉ bad h u ∧ b%2=1 ∧ b%3≠0 ∧
      run b (t b)=z ∧ FloorWord.peak b (t b)) :
    (A.card:ℝ)*z ≤ 32*RecordAntichain.C*u*2^h := by
  apply band l r a
  intro b hb
  obtain ⟨v,_,o,_,s,f⟩ := a b hb
  exact FloorWord.clock r o s f (by rw [←pow_succ']; exact (mem_Ico.mp v).2)

theorem total {Z : Finset ℕ} (l : 0<u) (r : ∀ z ∈ Z, 4≤z)
    (a : ∀ b ∈ A, b ∈ box h ∧ b%2=1 ∧ b%3≠0 ∧
      run b (t b) ∈ Z ∧ FloorWord.peak b (t b)) :
    (A.card:ℝ) ≤ (100*(ShellSharp.rate/2)^u +
      32*RecordAntichain.C*u*(∑ z ∈ Z, (1:ℝ)/z))*2^h := by
  let B := A \ bad h u
  let key := fun b => run b (t b)
  have m : Set.MapsTo key B Z := fun b hb => (a b (mem_sdiff.mp hb).1).2.2.2.1
  have p : (B.card:ℝ) ≤ 32*RecordAntichain.C*u*2^h*(∑ z ∈ Z, (1:ℝ)/z) := by
    rw [card_eq_sum_card_fiberwise m,Nat.cast_sum,mul_sum]
    apply sum_le_sum
    intro z hz
    have d := r z hz
    rw [mul_one_div,le_div_iff₀ (by exact_mod_cast (show 0<z by omega))]
    apply card (t:=t) l d
    intro b hb
    obtain ⟨v,e⟩ := mem_filter.mp hb
    obtain ⟨x,y⟩ := mem_sdiff.mp v
    obtain ⟨s,f,g,_,q⟩ := a b x
    exact ⟨s,y,f,g,e,q⟩
  have q : (A.card:ℝ) ≤ B.card + ((bad h u).card:ℝ) := by
    have w : A ⊆ B ∪ bad h u := by
      intro b hb
      by_cases k : b ∈ bad h u
      · exact mem_union_right _ k
      exact mem_union_left _ (mem_sdiff.mpr ⟨hb,k⟩)
    exact_mod_cast (card_le_card w).trans (card_union_le ..)
  linarith only [p,q,bound h u]

#print axioms card
#print axioms total
end
end FloorReturn
