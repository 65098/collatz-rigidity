-- Lean 4.30.0-rc2. A threshold linear in q forces more than q^2 distinct rich successor levels beyond q^2.
import GuardPeelHeight
namespace GuardPeelRank
open GuardPeelHeight GuardPeelSpread GuardMissEnergy GuardMissPair GuardMissPeel
open GuardWalkVolume StripStopping Finset Classical
noncomputable section
variable (D : ActiveWalk.Budget) (P : Family) (V : ℕ → ℕ → Finset ℕ) (i x : ℕ)
def distant (H q : ℕ) := (levels P V i x H).filter fun j => q^2≤j-i
def rate (q : ℕ) : ℝ := 3*factor D*q+192
theorem rank (a : clean P) (p : StripWidths.Regular i x) (H q : ℕ)
    (u : rate D q < outgoing P H V i x) : q^2 < (distant P V i x H q).card := by
  let U := distant P V i x H q
  let A := ((range H).filter (i<·)).filter fun j => ¬j-i<q^2
  have e : A.filter (rich P V i x) = U := by
    ext j;simp only [A,U,distant,levels,mem_filter,not_lt];tauto
  by_contra! b
  have g := GuardWalkRich.pos D
  have f : 1≤fee i x := by unfold fee;simp
  have t : 0<fee i x := by linarith
  have z : ∑ j∈U, ((kids P V i x j).card:ℝ)/2^(j-i) ≤ factor D*fee i x*q := by
    apply (sum_le_card_nsmul _ _ (factor D*fee i x*(1/(1+(q:ℝ)))) (fun j m => ?_)).trans
    · have h : (U.card:ℝ)≤(q:ℝ)^2 := by exact_mod_cast b
      rw [nsmul_eq_mul,← mul_div_assoc,← mul_div_assoc]
      rw [div_le_iff₀ (by positivity)]
      nlinarith only [mul_le_mul_of_nonneg_right h (mul_pos g t).le,
        mul_nonneg (mul_pos g t).le (Nat.cast_nonneg (α:=ℝ) q)]
    obtain ⟨r,l⟩ := mem_filter.mp m
    apply (unitCost D P V i x a p (mem_filter.mp (mem_filter.mp r).1).2).trans
    apply mul_le_mul_of_nonneg_left _ (mul_pos g t).le
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    exact add_le_add_right (Nat.cast_le.mpr (Nat.le_sqrt.mpr (by rwa [← pow_two]))) _
  have y : outgoing P H V i x * fee i x ≤ factor D*fee i x*(2*q)+(factor D*fee i x*q+192) := by
    unfold outgoing
    rw [div_mul_cancel₀ _ t.ne',← sum_filter_add_sum_filter_not _ (fun j => j-i<q^2)]
    apply add_le_add (near D P V i x a p H q)
    rw [← sum_filter_add_sum_filter_not A (rich P V i x),e]
    apply add_le_add z
    apply le_trans _ (reserve H i)
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg
      ((filter_subset (fun j => ¬rich P V i x j) A).trans (filter_subset _ _))
      (fun _ _ _ => by positivity))
    exact sum_le_sum fun j m => thin P V i x a (mem_filter.mp (mem_filter.mp (mem_filter.mp m).1).1).2
      (mem_filter.mp m).2
  unfold rate at u
  linarith only [y,mul_lt_mul_of_pos_right u t,f]

theorem pack {H F R n q W m} (a : good P) (p : x∈stage P H F R (n+1) i)
    (w : 0<W) (r : rate D q ≤ R n) (h : W*(m+1)≤q^2) :
    ∃ T ⊆ levels (stage P H F R n) (F n) i x H, m<T.card ∧
    (∀ j∈T, i+q^2+W≤j) ∧ (∀ j∈T,∀ k∈T,j<k → j+W≤k) := by
  let U := stage P H F R n
  have z := rank D U (F n) i x (fun j y v => a.1 j y (sub P H F R n j v))
    (a.2 i x (sub P H F R _ i p)) H q (r.trans_lt (inside P H F R p).2.2)
  obtain ⟨T,t,b,l,g⟩ := IslandPortVisitPack.pack (V:=distant U (F n) i x H q) (h:=i+q^2) w
    (fun j v => by
      obtain ⟨u,d⟩ := mem_filter.mp v
      have := (mem_filter.mp (mem_filter.mp u).1).2
      omega)
  refine ⟨T,t.trans (filter_subset _ _),?_,l,g⟩
  by_contra! c
  exact z.not_ge (b.trans ((Nat.mul_le_mul_left W (Nat.succ_le_succ c)).trans h))
#print axioms rank
#print axioms pack
end
end GuardPeelRank
