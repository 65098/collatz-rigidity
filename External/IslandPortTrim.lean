-- Lean 4.30.0-rc2. Finite-horizon pruning with dense children.
import IslandPortReserve
namespace IslandPortTrim
open IslandPortGrove IslandPortThick IslandPortReserve GuardSourceTower Classical
open GuardBloomCost (total)
noncomputable section

def fee (w M : ℕ) := (2:ℝ)^w * (∑' n : ℕ, if w+M<n then rent (n-w) else 1)
def bill (w M : ℕ) := (2:ℝ)^w * fee w M
theorem pos (w M : ℕ) : 0≤bill w M := by
  unfold bill fee
  apply mul_nonneg (by positivity)
  apply mul_nonneg (by positivity)
  apply tsum_nonneg;intro n;split
  · unfold rent;positivity
  norm_num

theorem cap {S : ℕ → Finset ℕ} (u : Fits S) {w r : ℕ} (v : r<2^w) (M H : ℕ) :
    total (poor S rent w r M) H ≤ fee w M := by
  let b := rent
  let A := marked S b w r M
  let k := fun n : ℕ => if w+M<n then b (n-w) else 1
  have sk : Summable k := by
    apply (summable_nat_add_iff (w+M+1)).mp
    apply ((summable_nat_add_iff (M+1)).mpr rents).congr
    intro n
    unfold k
    rw [if_pos (by omega),show n+(w+M+1)-w=n+(M+1) by omega]
  have a : Fits A := size u v M
  have h : total A (H+w) ≤ ∑' i, k i := by
    apply totalCap a _ (by intro i; unfold k; split <;> simp [b,rent] <;> positivity) sk
    intro i j l x t
    unfold k;split
    · rename_i d
      have f : w ≤ i := by
        by_contra! p
        simp [A,marked,p.not_ge] at t
      have z := inject (b:=b) (w:=w) (r:=r) (M:=M) u (show i≤j-w by omega) x
      rw [Nat.sub_add_cancel (by omega : w≤j)] at z
      apply (Nat.cast_le.mpr z).trans
      change x∈marked S b w r M i at t
      rw [marked,if_pos f] at t
      obtain ⟨y,q,rfl⟩ := Finset.mem_image.mp t
      have e := (Finset.mem_filter.mp q).2
      unfold Extend at e
      push Not at e
      have m := e (j-w) (by omega)
      rw [Nat.sub_add_cancel f,show j-w-i=j-i-w by omega] at m
      apply m.trans
      by_cases g : 0≤b (j-i-w)
      · exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)) g
      have := mul_neg_of_pos_of_neg (by positivity : (0:ℝ)<2^(j-i-w)) (lt_of_not_ge g)
      exact False.elim ((not_lt_of_ge ((Nat.cast_nonneg _).trans m)) this)
    rw [mul_one];exact_mod_cast trivialBound a l x
  have h1 : (∑ i∈Finset.range H,mass A (i+w))≤total A (H+w) := by
    have inj : Set.InjOn (fun i : ℕ => i+w) ↑(Finset.range H) :=
      fun _ _ _ _ e => Nat.add_right_cancel e
    rw [← Finset.sum_image inj (f:=mass A)]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro i e
      obtain ⟨n,t,rfl⟩ := Finset.mem_image.mp e
      exact Finset.mem_range.mpr (Nat.add_lt_add_right (Finset.mem_range.mp t) w)
    intro i _ _;unfold mass;positivity
  apply le_trans _ (mul_le_mul_of_nonneg_left (h1.trans h) (by positivity : (0:ℝ)≤2^w))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  unfold mass A b
  rw [mark,Finset.card_image_of_injective _ (fun _ _ e => Nat.add_right_cancel e),
    show i+w+1=i+1+w by omega,pow_add]
  exact le_of_eq (by field_simp;ring)

theorem trim {S : ℕ → Finset ℕ} (u : Fits S) (w M H : ℕ) :
    total S H ≤ total (nextSet S w M) H + bill w M := by
  have a : total S H ≤ total (nextSet S w M) H +
      ∑ i∈Finset.range H, ∑ r∈Finset.range (2^w), mass (poor S rent w r M) i := by
    unfold total
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro h _
    have sub : S h ⊆ nextSet S w M h ∪ (Finset.range (2^w)).biUnion (fun r => poor S rent w r M h) := by
      intro x m
      apply Finset.mem_union.mpr
      by_cases a : ∀ r<2^w, Extend S rent w r M h x
      · exact .inl (Finset.mem_filter.mpr ⟨m,a⟩)
      push Not at a
      obtain ⟨r,l,g⟩ := a
      exact .inr (Finset.mem_biUnion.mpr ⟨r,Finset.mem_range.mpr l,Finset.mem_filter.mpr ⟨m,g⟩⟩)
    simp only [mass,← Finset.sum_div,← add_div,← Nat.cast_sum,← Nat.cast_add]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr ((Finset.card_le_card sub).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _)))) (by positivity)
  
  rw [Finset.sum_comm (s:=Finset.range H) (t:=Finset.range (2^w))] at a
  apply a.trans
  apply add_le_add_right
  simpa [bill,total] using Finset.sum_le_card_nsmul (Finset.range (2^w))
    (fun r => total (poor S rent w r M) H) (fee w M)
    (fun r t => cap u (Finset.mem_range.mp t) M H)
#print axioms trim
end
end IslandPortTrim
