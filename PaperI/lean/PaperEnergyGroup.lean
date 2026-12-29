import PaperEnergyMixed

namespace PaperEnergy
open Finset
variable {m : ℕ}

def block (S : Finset ℕ) (color : ℕ → Fin m) (i : Fin m) :=
  S.filter (fun x => color x = i)

def color3 (color : ℕ → Fin m) (t : Triple) := (color t.1, color t.2.1, color t.2.2)

theorem group_count (S : Finset ℕ) (color : ℕ → Fin m) (u : ℕ) :
    count prod3 (S ×ˢ S ×ˢ S) u =
      ∑ t : Fin m × Fin m × Fin m,
        count prod3 (block S color t.1 ×ˢ block S color t.2.1 ×ˢ block S color t.2.2) u := by
  let U := (S ×ˢ S ×ˢ S).filter fun t => prod3 t = u
  have h := sum_fiberwise U (color3 color) (fun _ => (1:ℕ))
  simp only [sum_const, smul_eq_mul, mul_one] at h
  rw [show count prod3 (S ×ˢ S ×ˢ S) u = U.card by rfl, ← h]
  refine sum_congr rfl fun t _ => ?_
  unfold count
  congr 1
  rcases t with ⟨i,j,k⟩
  ext x
  simp [block, U, color3, and_assoc, and_comm, and_left_comm]

theorem group_card (S : Finset ℕ) (color : ℕ → Fin m) :
    ∑ i, (block S color i).card = S.card := by
  simpa [block] using sum_fiberwise S color (fun _ => (1:ℕ))

theorem grouped (S : Finset ℕ) (color : ℕ → Fin m) (p : Pos S)
    (h : ∀ i, let A := block S color i; mixed A A A ≤ 6*A.card^3) :
    mixed S S S ≤ 6*m^3*S.card^3 := by
  let V := S ×ˢ S ×ˢ S
  let I := V.image prod3
  let W := fun t : Fin m × Fin m × Fin m =>
    block S color t.1 ×ˢ block S color t.2.1 ×ˢ block S color t.2.2
  have z : ∀ t, ∀ a ∈ W t, prod3 a ∈ I := by
    intro t a ha
    simp only [W,block,mem_product,mem_filter] at ha
    exact mem_image_of_mem _ (mem_product.mpr ⟨ha.1.1,mem_product.mpr ⟨ha.2.1.1,ha.2.2.1⟩⟩)
  have pos : ∀ i, Pos (block S color i) := fun _ _ ha => p _ (mem_filter.mp ha).1
  have f (u : ℕ) : count prod3 V u * count prod3 V u ≤
      m^3 * ∑ t, count prod3 (W t) u * count prod3 (W t) u := by
    have g := sq_sum_le_card_mul_sum_sq (s:=univ) (f:=fun t => count prod3 (W t) u)
    rw [← sq, show count prod3 V u = _ from group_count S color u]
    simpa only [W, card_univ, Fintype.card_prod, Fintype.card_fin, Nat.cast_id,
      show m^3=m*(m*m) by ring, sq] using g
  have e : ∀ a ∈ V, prod3 a ∈ I := fun _ ha => mem_image_of_mem _ ha
  unfold mixed
  rw [regroup e]
  apply le_trans (sum_le_sum (fun u _ => f u))
  rw [← mul_sum, sum_comm]
  calc
    _ ≤ m^3 * ∑ t : Fin m × Fin m × Fin m,
        6*(block S color t.1).card*(block S color t.2.1).card*(block S color t.2.2).card := by
      refine Nat.mul_le_mul_left _ (sum_le_sum fun t _ => ?_)
      rw [← regroup (z t)]
      exact mixed_bound (pos _) (pos _) (pos _) (h _) (h _) (h _)
    _ = _ := by
      simp only [Fintype.sum_prod_type, ← mul_sum, ← sum_mul, group_card]
      ring

end PaperEnergy
#print axioms PaperEnergy.grouped
