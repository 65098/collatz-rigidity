-- Lean 4.30.0-rc2. Trade the number of genuine visits for the observation width.
import GuardMassDigit
namespace GuardMassFrequency
open GuardBloomCost GuardMassLocal GuardMassReduce GuardMissEnergy GuardSourceTower Finset Classical
noncomputable section
theorem scale : ∃ C : ℝ, 1≤C ∧ ∀ P : Family, (∀ j,P j ⊆ DepthPool.pool j) →
    ∀ m s n : ℕ, 0<m → 0<s → ∀ T : Finset ℕ, T.card≤(s*n)^2 →
    (m:ℝ)*(∑ j∈T,mass (rareAt P ((m*s)^2) (s^2-1)) j) ≤ m*(s:ℝ)^2+5*C*(s*n) := by
  obtain ⟨C,c,h⟩ := block
  refine ⟨C,c,fun P p m s n b f T t => ?_⟩
  have a : 0<(s:ℝ) := by exact_mod_cast f
  have l : 0≤C := by linarith
  let W := (m*s)^2
  let k := s^2-1
  let H := (m*s*n)^2
  rw [← sum_filter_add_sum_filter_not T (fun j => j<H),mul_add,
    show (m:ℝ)*(s:ℝ)^2+5*C*(s*n)=(m*s^2+3*C*(s*n))+2*C*(s*n) by ring]
  apply add_le_add
  · have e := early P c p (h P p) (m*s) k n (by positivity)
    have z : (k:ℝ)+1=(s:ℝ)^2 := by
      exact_mod_cast Nat.sub_add_cancel (by exact Nat.pow_pos f : 1≤s^2)
    rw [z,Nat.cast_mul] at e
    have d : ∑ j∈T.filter (fun j => j<H),mass (rareAt P W k) j ≤ total (rareAt P W k) H :=
      sum_le_sum_of_subset_of_nonneg (fun j v => mem_range.mpr (mem_filter.mp v).2)
        (fun _ _ _ => by unfold mass;positivity)
    apply le_trans (mul_le_mul_of_nonneg_left d (by positivity : 0≤(m:ℝ)))
    apply le_of_mul_le_mul_left _ a
    unfold W H
    linarith only [e]
  by_cases z : n=0
  · subst n
    have : T=∅ := card_eq_zero.mp (by simpa using t)
    simp [this]
  have n0 : 0<n := Nat.pos_of_ne_zero z
  apply le_of_mul_le_mul_left _ (by positivity : 0<(s:ℝ)*n)
  rw [← mul_assoc,mul_sum]
  apply (sum_le_card_nsmul _ _ (C*2) (fun j v => ?_)).trans
  · rw [nsmul_eq_mul]
    have u : (((T.filter (fun j => ¬j<H)).card):ℝ) ≤ ((s:ℝ)*n)^2 := by
      exact_mod_cast (card_filter_le _ _).trans t
    nlinarith only [mul_le_mul_of_nonneg_right u l]
  apply le_trans _ (atHeight P (h P p) (r:=m*s*n) (le_of_not_gt (mem_filter.mp v).2))
  rw [Nat.cast_mul,Nat.cast_mul,show (s:ℝ)*n*m=m*s*n by ring]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (Nat.cast_le.mpr
    (card_le_card (show rareAt P ((m*s)^2) (s^2-1) j ⊆ P j from filter_subset _ _))) (by positivity)) (by positivity)

variable (P : Family)
def many (m s j : ℕ) := (P j).filter fun y => s^2 ≤ (past P ((m*s)^2) j y).card
theorem dense (p : ∀ j,P j ⊆ DepthPool.pool j) (b : ¬Small P) :
    ∃ m : ℕ, 0<m ∧ ∀ s : ℕ, 0<s → ¬Small (many P m s) := by
  obtain ⟨C,c,h⟩ := scale
  unfold GuardMassReduce.Small at b
  push Not at b
  obtain ⟨ε,e,g⟩ := b
  obtain ⟨m,l⟩ := exists_nat_gt (10*C/ε)
  have a : 0<(m:ℝ) := lt_trans (by positivity : (0:ℝ)<10*C/ε) l
  have u : 0<m := by exact_mod_cast a
  have w := (div_lt_iff₀ e).mp l
  refine ⟨m,u,fun s r z => ?_⟩
  obtain ⟨B,i,t⟩ := z (ε/2) (by positivity)
  obtain ⟨q,T,v,o⟩ := g (B+(s:ℝ)^2+ε/2*s) (by positivity)
  let n := q/s+1
  have j : q≤s*n := by unfold n;rw [Nat.mul_add,Nat.mul_one];have := Nat.mod_add_div q s;have := Nat.mod_lt q r;omega
  have y : (s:ℝ)*n ≤ q+s := by exact_mod_cast (show s*n≤q+s by
    unfold n;rw [Nat.mul_add,Nat.mul_one];exact Nat.add_le_add_right (Nat.mul_div_le q s) _)
  have k := h P p m s n u r T (v.trans (Nat.pow_le_pow_left j 2))
  have f : ∑ j∈T,mass (rareAt P ((m*s)^2) (s^2-1)) j ≤ (s:ℝ)^2+ε/2*(q+s) := by
    apply le_of_mul_le_mul_left _ a
    linarith only [k,mul_le_mul_of_nonneg_left y (by positivity : 0≤5*C),
      mul_le_mul_of_nonneg_right w.le (by positivity : 0≤(q:ℝ)+s)]
  apply o.not_ge
  apply le_trans _ ((add_le_add f (t q T v)).trans (le_of_eq (by ring)))
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro j _
  unfold mass
  rw [← add_div,← Nat.cast_add]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro x h
  rcases le_or_gt (s^2) (past P ((m*s)^2) j x).card with l|l
  · exact mem_union_right _ (mem_filter.mpr ⟨h,l⟩)
  exact mem_union_left _ (mem_filter.mpr ⟨h,by omega⟩)
def lags (W : ℕ) := (Ico 1 (W+1)).filter fun d => ¬Small (pair P d)
theorem positive (p : ∀ j,P j ⊆ DepthPool.pool j) (b : ¬Small P) :
    ∃ m : ℕ, 0<m ∧ ∀ s : ℕ, 0<s → s^2 ≤ (lags P ((m*s)^2)).card := by
  obtain ⟨m,u,z⟩ := dense P p b
  refine ⟨m,u,fun s r => ?_⟩
  by_contra! h
  let W := (m*s)^2
  let F := (Ico 1 (W+1)).filter fun d => Small (pair P d)
  apply z s r
  apply mono _ (GuardMassReduce.union (pair P) F (fun _ v => (mem_filter.mp v).2))
  intro j x v
  obtain ⟨a,t⟩ := mem_filter.mp v
  by_contra n
  apply h.not_ge
  apply t.trans
  apply card_le_card_of_injOn (fun i => j-i)
  · intro i f
    obtain ⟨y,w⟩ := mem_filter.mp f
    obtain ⟨e,d⟩ := mem_filter.mp y
    have := mem_range.mp e
    have l : j-i∈Ico 1 (W+1) := mem_Ico.mpr ⟨by omega,by unfold W;omega⟩
    exact mem_filter.mpr ⟨l,fun m => n (mem_biUnion.mpr
      ⟨j-i,mem_filter.mpr ⟨l,m⟩,mem_filter.mpr ⟨a,by omega,by rwa [show j-(j-i)=i by omega]⟩⟩)⟩
  · intro i f k l e
    have := mem_range.mp (mem_filter.mp (mem_filter.mp f).1).1
    have := mem_range.mp (mem_filter.mp (mem_filter.mp l).1).1
    change j-i=j-k at e
    omega
#print axioms scale
#print axioms dense
#print axioms positive
end
end GuardMassFrequency
