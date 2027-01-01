import Columns
namespace Assembly
open scoped Classical
open Finset ActualSet RankAudit
variable {T : Finset ℕ} {P : ℕ}

theorem layerCard (htp : Pos T) (hp : 3 ≤ P) (s : Sep P T) (H j : ℕ) :
    (layer (keep P H T) j).card =
    ∑ q : base P T, (ht T H q.val - j) := by
  let q := fun i : base P T => i.val
  let h := fun i : base P T => ht T H i.val - j
  have e : layer (keep P H T) j = points (fun _ => 0) q (fun i => range (h i)) := by
    ext x
    simp only [layerMem,keep,points,mem_biUnion,mem_univ,true_and,mem_image,mem_range,zero_add]
    constructor
    · rintro ⟨i,l,hl,eq⟩
      have le : j ≤ l := by
        by_contra! lt
        have d : 3 ∣ i.val := by
          have a : i.val = x*3^(j-l) := by
            apply Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 3^l)
            rw [eq,mul_assoc,← pow_add,Nat.sub_add_cancel lt.le]
          exact a.symm ▸ dvd_mul_of_dvd_right (dvd_pow_self _ (by omega : j-l ≠ 0)) _
        exact (mem_filter.mp (mem_filter.mp i.property).1).2 d
      refine ⟨i,l-j,by unfold h; omega,?_⟩
      apply Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 3^j)
      rw [mul_assoc,← pow_add,Nat.sub_add_cancel le,← eq]
    · rintro ⟨i,l,hl,rfl⟩
      unfold h at hl
      exact ⟨i,l+j,by omega,by rw [pow_add,mul_assoc]⟩
  rw [e,points,card_biUnion]
  · apply sum_congr rfl
    intro i _
    rw [card_image_of_injOn,card_range]
    intro l _ k _ eq
    exact Nat.pow_right_injective (by decide : 2 ≤ 3)
      (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero ((privateBase htp hp s).1 i)) (by simpa [q] using eq))
  · intro i _ k _ ne
    apply disjoint_left.mpr
    intro n hi hk
    obtain ⟨l,_,rfl⟩ := mem_image.mp hi
    obtain ⟨r,_,eq⟩ := mem_image.mp hk
    exact ne (column_eq (a:=fun _ => 0) (privateBase htp hp s) eq.symm)

theorem diffStats (ho : OnlyOdd T) {G : Finset ℕ} (inc : G ⊆ T) (j : ℕ) :
    |((layer G j).card:ℝ) - (T.card:ℝ)*(1/3:ℝ)^j| ≤
      2*(breaks T).card + (T.card - (G.card:ℝ)) := by
  have a : layer G j ⊆ layer T j := fun x hx => (layerMem _ _).mpr (inc ((layerMem _ _).mp hx))
  have b : (layer T j \ layer G j).card ≤ (T \ G).card := by
    apply card_le_card_of_injOn (fun x => x*3^j)
    · intro x hx
      simpa only [Set.mem_setOf_eq,mem_coe,mem_sdiff,layerMem] using hx
    · exact fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_right (by positivity) e
  rw [card_sdiff_of_subset a,card_sdiff_of_subset inc] at b
  have c : ((layer G j).card:ℝ) ≤ (layer T j).card := by exact_mod_cast card_le_card a
  have d : ((layer T j).card:ℝ) + G.card ≤ (layer G j).card + T.card := by
    exact_mod_cast (show (layer T j).card + G.card ≤ (layer G j).card + T.card by
      have := card_le_card inc; omega)
  obtain ⟨u,v⟩ := abs_le.mp (layerStats T ho j).2.2
  rw [abs_le]; constructor <;> linarith
