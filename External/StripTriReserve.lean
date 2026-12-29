-- Lean 4.30.0-rc2. Reserve the cost of every still occupied vertex.
-- Removing one vertex can only lower the future budget in every other slice.
import StripTriCost
namespace StripTriReserve
open StripGateCore StripTriPeel StripTriGraph StripTriCost StripGateBridge
open StripTriStamp Finset Classical
noncomputable section

theorem mono {A B} {S T : Edges} (p : S⊆T) : cost A B S ≤ cost A B T :=
  Nat.add_le_add (Nat.mul_le_mul_right _ (card_le_card (image_subset_image p)))
    (Nat.mul_le_mul_right _ (card_le_card (image_subset_image p)))

theorem reserve (A B : ℕ) (S : Edges) :
    ∃ T⊆S, bi A B T ∧ (S \ T).card + cost A B T ≤ cost A B S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases a : bi A B S
    · exact ⟨S,Subset.rfl,a,by simp⟩
    unfold bi at a
    push Not at a
    obtain ⟨p,m,t⟩ := a
    have step (f : ℕ × ℕ → ℕ) (d : ℕ) (c : (row S f p).card≤d)
        (e : cost A B (S \ row S f p)+d≤cost A B S) :
        ∃ T⊆S, bi A B T ∧ (S \ T).card + cost A B T ≤ cost A B S := by
      let W := S \ row S f p
      have u : W ⊂ S := ⟨sdiff_subset, fun s =>
        (mem_sdiff.mp (s m)).2 (mem_filter.mpr ⟨m,rfl⟩)⟩
      obtain ⟨T,b,r,k⟩ := ih W u
      refine ⟨T,b.trans sdiff_subset,r,?_⟩
      have z : S \ T ⊆ (W \ T) ∪ row S f p := by
        intro x j
        by_cases g : x∈row S f p
        · exact mem_union_right _ g
        exact mem_union_left _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp j).1,g⟩,
          (mem_sdiff.mp j).2⟩)
      have h := (card_le_card z).trans (card_union_le _ _)
      change cost A B W + d ≤ cost A B S at e
      omega
    by_cases v : B<(row S Prod.fst p).card
    · apply step Prod.snd A (t v)
      rw [cost,cost,add_assoc,← Nat.succ_mul]
      exact Nat.add_le_add (Nat.mul_le_mul_right _ (card_le_card (image_subset_image sdiff_subset)))
        (Nat.mul_le_mul_right _ (thinner m _))
    apply step Prod.fst B (le_of_not_gt v)
    rw [cost,cost,add_right_comm,← Nat.succ_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (thinner m _))
      (Nat.mul_le_mul_right _ (card_le_card (image_subset_image sdiff_subset)))

def bank (n h k : ℕ) :=
  ∑ m∈Ioo k h, ∑ c∈codes n,
    cost (lim n h (h-m)) (lim n h (m-k)) (graph n h m k c)
theorem price {n h m k : ℕ} (a : 5000≤n) (u : m<h) (v : k<m) (c : Code) :
    cost (lim n h (h-m)) (lim n h (m-k)) (graph n h m k c)*poly n h ≤ 2*2^(h-k) := by
  rw [cost,add_mul,mul_assoc,mul_assoc,two_mul]
  have t (l) : lim n h l*poly n h ≤ 2^l := Nat.div_mul_le_self _ _
  apply Nat.add_le_add
  · apply (Nat.mul_le_mul (leftCount a u c) (t _)).trans
    rw [← pow_add,show h-m+(m-k)=h-k by omega]
  apply (Nat.mul_le_mul (rightCount a v c) (t _)).trans
  rw [← pow_add,show m-k+(h-m)=h-k by omega]

theorem bound {n h k : ℕ} (a : 5000≤n) (z : 0<h) :
    bank n h k * StripGateAvoid.fee h ≤ 2^(precision n+(h-k)) := by
  have b : bank n h k*poly n h≤h*((codes n).card*(2*2^(h-k))) := by
    rw [bank,sum_mul]
    apply (sum_le_card_nsmul _ _ ((codes n).card*(2*2^(h-k))) (fun m w => ?_)).trans
    · rw [smul_eq_mul,Nat.card_Ioo]; exact Nat.mul_le_mul_right _ (by omega)
    obtain ⟨v,u⟩ := mem_Ioo.mp w
    rw [sum_mul]
    exact (sum_le_card_nsmul _ _ _ (fun c _ => price a u v c)).trans_eq (smul_eq_mul _ _)
  have d : 0<(tags n).card := by
    simp only [tags,StripGateFixed.stamps,card_product,card_range,radix]; positivity
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0<2*h*(tags n).card^3)
  rw [factors] at b
  rw [show bank n h k*StripGateAvoid.fee h*(2*h*(tags n).card^3)=bank n h k*poly n h
    by unfold poly;ring]
  exact b.trans (by rw [pow_add];exact le_of_eq (by ring))

#print axioms reserve
#print axioms bound
end
end StripTriReserve
