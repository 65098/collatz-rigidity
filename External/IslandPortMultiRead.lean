-- Lean 4.30.0-rc2. One shared prediction label, even with source-dependent window positions.
import IslandPortMultiAnchor
namespace IslandPortMultiRead
open IslandPortMultiAnchor StripAnchor CrossScale Classical
noncomputable section
variable {Y : Table} {N W : ℕ} {A U : Finset ℕ}
theorem product (p : Fits Y) (l : 96≤W) (s : A ⊆ Finset.range (2^N))
    (v : ∀ t∈U, W≤t ∧ t≤N) (b : sep W U)
    (a : ∀ y∈A, ∀ t∈U, hit Y W t y) :
    (A.card:ℝ)/2^N ≤ (price W)^U.card := by
  induction U using Finset.strongInductionOn generalizing A N with
  | _ U ih =>
    rcases U.eq_empty_or_nonempty with rfl|ne
    · rw [Finset.card_empty,pow_zero,div_le_iff₀ (by positivity),one_mul]
      exact_mod_cast (Finset.card_le_card s).trans_eq (Finset.card_range _)
    let t := U.max' ne
    have m : t∈U := U.max'_mem ne
    let V := U.erase t
    have sub : V ⊆ U := Finset.erase_subset _ _
    have cut (i) (e : i∈V) : W ≤ i ∧ i≤t-W := by
      have lt : i<t := lt_of_le_of_ne (U.le_max' _ (sub e)) (Finset.mem_erase.mp e).1
      exact ⟨(v i (sub e)).1,Nat.le_sub_of_add_le (b i (sub e) t m lt)⟩
    let C := A.image (fun y => y%2^(t-W))
    have f : C ⊆ Finset.range (2^(t-W)) := by
      intro x e
      obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp e
      exact Finset.mem_range.mpr (Nat.mod_lt _ (by positivity))
    have z : ∀ y∈C, ∀ i∈V, hit Y W i y := by
      intro x e i d
      obtain ⟨y,q,rfl⟩ := Finset.mem_image.mp e
      unfold hit
      rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (cut i d).2),
        Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 ((Nat.sub_le i W).trans (cut i d).2))]
      exact a y q i (sub d)
    have h := ih V (Finset.erase_ssubset m) f cut
      (fun i e j r => b i (sub e) j (sub r)) z
    apply (IslandPortMultiAnchor.append p l (v t m).1 (v t m).2 s (fun y e => a y e t m)).trans
    rw [show U.card = V.card+1 from (Finset.card_erase_add_one m).symm, pow_succ]
    exact mul_le_mul_of_nonneg_right h (by unfold price; positivity)

def reads (Y : Table) (W : ℕ) (U : Finset ℕ) (y : ℕ) :=
  (∀ t∈U, W≤t) ∧ sep W U ∧ ∀ t∈U, hit Y W t y

theorem shared {α : Type*} (C : Finset α) (Z : α → Table) (p : ∀ c∈C, Fits (Z c))
    (l : 96≤W) (s : A ⊆ Finset.range (2^N)) (d : ℕ)
    (a : ∀ y∈A, ∃ c∈C, ∃ U ⊆ Finset.range (N+1), U.card=d ∧ reads (Z c) W U y) :
    (A.card:ℝ)/2^N ≤ C.card*((N+1).choose d:ℝ)*(price W)^d := by
  let J := C ×ˢ (Finset.range (N+1)).powersetCard d
  let F := fun z : α × Finset ℕ => A.filter (reads (Z z.1) W z.2)
  have sub : A⊆J.biUnion F := by
    intro y m
    obtain ⟨c,u,T,v,k,r⟩ := a y m
    exact Finset.mem_biUnion.mpr ⟨(c,T),Finset.mem_product.mpr ⟨u,Finset.mem_powersetCard.mpr
      ⟨v,k⟩⟩,Finset.mem_filter.mpr ⟨m,r⟩⟩
  apply le_trans (b:=∑ z∈J, ((F z).card:ℝ)/2^N)
  · rw [← Finset.sum_div,← Nat.cast_sum]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr
      ((Finset.card_le_card sub).trans Finset.card_biUnion_le)) (by positivity)
  rw [show (C.card:ℝ)*((N+1).choose d:ℝ)=J.card by simp [J],← nsmul_eq_mul]
  apply Finset.sum_le_card_nsmul
  intro z e
  obtain ⟨u,t⟩ := Finset.mem_product.mp e
  obtain ⟨v,k⟩ := Finset.mem_powersetCard.mp t
  rcases (F z).eq_empty_or_nonempty with g|ne
  · rw [g,Finset.card_empty,Nat.cast_zero,zero_div];unfold price;positivity
  obtain ⟨y,q⟩ := ne
  obtain ⟨_,f,b,_⟩ := Finset.mem_filter.mp q
  rw [← k]
  exact product (p _ u) l ((Finset.filter_subset _ _).trans s)
    (fun i r => ⟨f i r,Nat.le_of_lt_succ (Finset.mem_range.mp (v r))⟩)
    b (fun x w => (Finset.mem_filter.mp w).2.2.2)
#print axioms shared
end
end IslandPortMultiRead
