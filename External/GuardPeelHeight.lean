-- Lean 4.30.0-rc2. A quadratic height budget per round on a single branch.
import GuardPeelClock
namespace GuardPeelHeight
open GuardMissEnergy GuardMissPair GuardMissPeel GuardPeelSpread GuardPeelFiber
open GuardWalkVolume GuardWalkWeight GuardBloomCost StripStopping Finset Classical
noncomputable section
def rent (d : ℕ) : ℝ := 1/(1+(d.sqrt:ℝ))
theorem price (q : ℕ) : ∑ d∈range (q^2), rent d ≤ 2*(q:ℝ) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show (q+1)^2=q^2+(2*q+1) by ring,sum_range_add]
    have a : ∑ d∈range (2*q+1), rent (q^2+d) ≤ 2 := by
      apply (sum_le_card_nsmul _ _ (1/(1+(q:ℝ))) (fun d _ => ?_)).trans
      · rw [card_range,nsmul_eq_mul,← mul_div_assoc,div_le_iff₀ (by positivity)]
        push_cast;linarith
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      have b : q ≤ (q^2+d).sqrt := Nat.le_sqrt.mpr (by rw [← pow_two];omega)
      exact add_le_add_right (Nat.cast_le.mpr b) _
    push_cast;linarith
variable (D : ActiveWalk.Budget) (P : Family) (V : ℕ → ℕ → Finset ℕ) (i x : ℕ)
theorem unitCost (a : clean P) (p : StripWidths.Regular i x) {j : ℕ} (l : i<j) :
    ((kids P V i x j).card:ℝ)/2^(j-i) ≤ factor D*fee i x*rent (j-i) := by
  have m : kids P V i x j ⊆ IslandPortReturn.fiber DepthPool.pool i x j := by
    intro y t
    obtain ⟨u,b⟩ := mem_filter.mp (mem_filter.mp t).1
    exact mem_filter.mpr ⟨(a j y u).1,b⟩
  apply (div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card m)) (by positivity : (0:ℝ)≤2^(j-i))).trans
  rw [(exactRate l.le x).2]
  apply le_trans (mul_le_of_le_one_right (by unfold StripLaw.portion;positivity) (exactRate l.le x).1)
  apply (sandwich D (mem_range.mp (fitsPool i p.1)) p.2 (j-i)).2.trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (GuardWalkRich.pos D).le
  unfold curve fee StripWidths.gap rent
  rw [← mul_div_assoc,mul_one]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

theorem near (a : clean P) (p : StripWidths.Regular i x) (H q : ℕ) :
    let T := ((range H).filter (i<·)).filter (fun j => j-i<q^2)
    ∑ j∈T, ((kids P V i x j).card:ℝ)/2^(j-i) ≤ factor D*fee i x*(2*q) := by
  intro T
  let f := fun j => j-i
  have s : T.image f ⊆ range (q^2) := by
    intro d t
    obtain ⟨j,m,rfl⟩ := mem_image.mp t
    exact mem_range.mpr (mem_filter.mp m).2
  have inj : Set.InjOn f (T : Set ℕ) := by
    intro b l c m e
    have := (mem_filter.mp (mem_filter.mp l).1).2
    have := (mem_filter.mp (mem_filter.mp m).1).2
    unfold f at e;omega
  have h := (sum_le_sum_of_subset_of_nonneg (f:=rent) s (fun _ _ _ => by unfold rent;positivity)).trans (price q)
  rw [sum_image inj] at h
  apply le_trans _ (mul_le_mul_of_nonneg_left h (by have := GuardWalkRich.pos D;unfold fee;positivity))
  rw [mul_sum]
  exact sum_le_sum fun j m => unitCost D P V i x a p (mem_filter.mp (mem_filter.mp m).1).2

theorem farRich (a : clean P) (p : StripWidths.Regular i x) (H q : ℕ)
    (u : 2*factor D*q+192 < outgoing P H V i x) :
    ∃ j∈levels P V i x H, i+q^2≤j := by
  by_contra! b
  have l : outgoing P H V i x * fee i x ≤ factor D*fee i x*(2*q)+192 := by
    unfold outgoing
    rw [div_mul_cancel₀ _ (by unfold fee;positivity),← sum_filter_add_sum_filter_not _ (fun j => j-i<q^2)]
    apply add_le_add (near D P V i x a p H q)
    apply le_trans _ (reserve H i)
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg
      (filter_subset (fun j => ¬j-i<q^2) _) (fun _ _ _ => by positivity))
    apply sum_le_sum
    intro j m
    obtain ⟨z,d⟩ := mem_filter.mp m
    exact thin P V i x a (mem_filter.mp z).2 (fun r => by have o := (mem_filter.mp z).2;have := b j (mem_filter.mpr ⟨z,r⟩);omega)
  have f : 1≤fee i x := by unfold fee;simp
  linarith only [l,f,mul_lt_mul_of_pos_right u (by linarith : 0<fee i x)]

def good (P : Family) := clean P ∧ ∀ i, ∀ x∈P i, StripWidths.Regular i x
theorem hop {H F R n} (a : good P) (m : x∈stage P H F R (n+1) i)
    (q : ℕ) (u : 2*factor D*q+192 ≤ R n) :
    ∃ j∈levels (stage P H F R n) (F n) i x H, i+q^2≤j ∧
      ∃ y∈stage P H F R n j, y%2^(i+1)=x ∧ keep (stage P H F R n) (F n) i j y := by
  have z := (inside P H F R m).2.2
  obtain ⟨j,t,l⟩ := farRich D _ _ i x (fun j y r => a.1 j y (sub P H F R n j r))
    (a.2 i x (sub P H F R (n+1) i m)) H q (u.trans_lt z)
  refine ⟨j,t,l,?_⟩
  have c : 0<(states (stage P H F R n) (F n) i x j).card :=
    (Nat.two_pow_pos _).trans_le (mem_filter.mp t).2
  obtain ⟨_,h⟩ := card_pos.mp c
  obtain ⟨y,v,_⟩ := mem_image.mp h
  obtain ⟨p,b⟩ := mem_filter.mp v
  exact ⟨y,(mem_filter.mp p).1,(mem_filter.mp p).2,b⟩

theorem budget {H F R n} (a : good P) (q : ℕ → ℕ)
    (u : ∀ t<n, 2*factor D*q t+192 ≤ R t)
    (m : x∈stage P H F R n i) (l : i<H) :
    i + ∑ t∈range n, (q t)^2 < H := by
  induction n generalizing i x with
  | zero => simpa
  | succ n ih =>
    obtain ⟨j,t,d,y,v,_⟩ := hop D P i x a m (q n) (u _ (by omega))
    have e := ih j y (fun t h => u t (by omega)) v
      (mem_range.mp (mem_filter.mp (mem_filter.mp t).1).1)
    rw [sum_range_succ]
    omega
#print axioms near
#print axioms hop
#print axioms budget
end
end GuardPeelHeight
