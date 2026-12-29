-- Lean 4.30.0-rc2. Pay only the first k+1 actual prefixes in each fixed-width block.
import GuardMassVisits
namespace GuardMassLocal
open GuardMissEnergy GuardSourceTower GuardBloomCost IslandPortVisitBill Finset Classical
noncomputable section
variable (P : Family)
def past (W j y : ℕ) := (visits P j y).filter (fun i => j ≤ i+W)
def rareAt (W k j : ℕ) := (P j).filter (fun y => (past P W j y).card ≤ k)
def restricted (a b j : ℕ) := (P j).filter fun _ => j∈Ico a b
theorem sub {W k a j : ℕ} (l : j∈Ico a (a+W)) :
    rareAt P W k j ⊆ low (restricted P a (a+W)) k j := by
  intro y p
  obtain ⟨v,e⟩ := mem_filter.mp p
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨v,l⟩,le_trans (card_le_card ?_) e⟩
  intro i h
  obtain ⟨r,b⟩ := mem_filter.mp h
  obtain ⟨m,t⟩ := mem_filter.mp b
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨r,m⟩,by have := (mem_Ico.mp l).2;have := (mem_Ico.mp t).1;omega⟩

theorem block : ∃ C : ℝ, 1≤C ∧ ∀ P : Family, (∀ j,P j ⊆ DepthPool.pool j) →
    ∀ W k a r : ℕ, r^2≤a →
    (r:ℝ)*(∑ j∈Ico a (a+W),mass (rareAt P W k) j) ≤ C*((k:ℝ)+1) := by
  obtain ⟨C,c,g⟩ := ActiveWalk.allBad
  refine ⟨C+1,by linarith,fun P s W k a r l => ?_⟩
  by_cases h : 1≤r
  · have u : inside (restricted P a (a+W)) r := by
      intro i x m
      obtain ⟨p,v⟩ := mem_filter.mp m
      exact ⟨l.trans (mem_Ico.mp v).1,s i p⟩
    have z := rare u k (a+W) (by omega)
    apply le_trans _ ((mul_le_mul_of_nonneg_left z (Nat.cast_nonneg r)).trans ?_)
    · apply mul_le_mul_of_nonneg_left _ (by positivity)
      unfold total
      apply le_trans _ (sum_le_sum_of_subset_of_nonneg (show Ico a (a+W) ⊆ range (a+W)
        from fun _ t => mem_range.mpr (mem_Ico.mp t).2) (fun _ _ _ => by unfold mass;positivity))
      exact sum_le_sum fun j m => div_le_div_of_nonneg_right (Nat.cast_le.mpr
        (card_le_card (sub P m))) (by positivity)
    · rw [mul_left_comm,mul_comm (C+1)]
      exact mul_le_mul_of_nonneg_left ((g r h).trans (by linarith)) (by positivity)
  rw [show r=0 by omega,Nat.cast_zero,zero_mul];positivity

theorem initial (s : ∀ j,P j ⊆ DepthPool.pool j) (W k : ℕ) :
    ∑ j∈range W,mass (rareAt P W k) j ≤ (k:ℝ)+1 := by
  rw [← Nat.cast_one (R:=ℝ),← Nat.cast_add]
  apply le_trans _ (IslandPortReserve.lowTotal
    (S:=restricted P 0 (0+W)) (fun j => (filter_subset _ _).trans ((s j).trans (fitsPool j))) k W)
  unfold total
  apply sum_le_sum
  intro j m
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card (sub P
    (mem_Ico.mpr ⟨Nat.zero_le _,by simpa using mem_range.mp m⟩)))) (by positivity)
theorem early {C : ℝ} (p : 1≤C) (s : ∀ j,P j ⊆ DepthPool.pool j)
    (g : ∀ W k a r : ℕ, r^2≤a →
      (r:ℝ)*(∑ j∈Ico a (a+W),mass (rareAt P W k) j) ≤ C*((k:ℝ)+1))
    (w k q : ℕ) (b : 0<w) :
    (w:ℝ)*total (rareAt P (w^2) k) ((w*q)^2) ≤ ((k:ℝ)+1)*(w+3*C*q) := by
  let f := mass (rareAt P (w^2) k)
  induction q with
  | zero => simp [total];positivity
  | succ q ih =>
    by_cases z : q=0
    · subst q
      simp only [zero_add,mul_one,Nat.cast_one]
      have l := mul_le_mul_of_nonneg_left (initial P s (w^2) k) (Nat.cast_nonneg (α:=ℝ) w)
      unfold total
      nlinarith
    have r : 0<(q:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero z
    let N := (w*q)^2
    have h (n : ℕ) :
        (w:ℝ)*∑ j∈Ico N (N+n*w^2), f j ≤ (n:ℝ)*(C*(k+1))/q := by
      induction n with
      | zero => simp
      | succ n ih =>
        have m := g (w^2) k (N+n*w^2) (w*q) (Nat.le_add_right _ _)
        rw [Nat.cast_mul,mul_comm (w:ℝ),mul_assoc] at m
        have a := (le_div_iff₀' r).mpr m
        rw [Nat.succ_mul,← Nat.add_assoc,← sum_Ico_consecutive _ (by omega : N≤N+n*w^2)
          (Nat.le_add_right _ _),mul_add,Nat.cast_succ,add_mul,one_mul,add_div]
        exact add_le_add ih a
    have e : (w*(q+1))^2=N+(2*q+1)*w^2 := by unfold N;ring
    have l := h (2*q+1)
    have u : (w:ℝ)*∑ j∈Ico N (N+(2*q+1)*w^2), f j ≤ 3*C*(k+1) := by
      apply l.trans
      rw [div_le_iff₀ r]
      push_cast
      have : (1:ℝ) ≤ q := by exact_mod_cast Nat.pos_of_ne_zero z
      have pos : 0≤C := by linarith
      nlinarith only [mul_le_mul_of_nonneg_right this (show 0≤C*((k:ℝ)+1) by positivity)]
    rw [sum_Ico_eq_sub _ (Nat.le_add_right _ _)] at u
    rw [e,Nat.cast_succ]
    unfold total at *
    unfold N f at *
    linarith only [u,ih]

theorem atHeight {C : ℝ} (g : ∀ W k a r : ℕ, r^2≤a →
      (r:ℝ)*(∑ j∈Ico a (a+W),mass (rareAt P W k) j) ≤ C*((k:ℝ)+1))
    {j r : ℕ} (l : r^2≤j) :
    (r:ℝ)*mass P j ≤ C*2 := by
  have b := g 1 1 j r l
  have e : rareAt P 1 1 j=P j := by
    apply filter_true_of_mem
    intro y _
    have a : past P 1 j y ⊆ {j-1} := by
      intro i v
      obtain ⟨t,u⟩ := mem_filter.mp v
      have := mem_range.mp (mem_filter.mp t).1
      exact mem_singleton.mpr (by omega)
    exact (card_le_card a).trans (card_singleton _).le
  simpa [mass,e,show (1:ℝ)+1=2 by norm_num] using b

theorem sparse : ∃ C : ℝ, 1≤C ∧ ∀ P : Family, (∀ j,P j ⊆ DepthPool.pool j) →
    ∀ w k q : ℕ, 0<w → ∀ T : Finset ℕ, T.card≤q^2 →
    (w:ℝ)*(∑ j∈T,mass (rareAt P (w^2) k) j) ≤ ((k:ℝ)+1)*(w+3*C*q)+2*C*q := by
  obtain ⟨C,p,h⟩ := block
  refine ⟨C,p,fun P s w k q b T t => ?_⟩
  rw [← sum_filter_add_sum_filter_not T (fun j => j<(w*q)^2),mul_add]
  apply add_le_add
  · apply le_trans _ (early P p s (h P s) w k q b)
    exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
      (fun j m => mem_range.mpr (mem_filter.mp m).2) (fun _ _ _ => by unfold mass;positivity)) (by positivity)
  by_cases z : q=0
  · subst q
    have : T=∅ := card_eq_zero.mp (by simpa using t)
    simp [this]
  apply le_of_mul_le_mul_left _ (show 0<(q:ℝ) by exact_mod_cast Nat.pos_of_ne_zero z)
  rw [← mul_assoc,mul_comm (q:ℝ) (w:ℝ),mul_sum]
  apply (sum_le_card_nsmul _ _ (C*2) (fun j m => ?_)).trans
  · rw [nsmul_eq_mul]
    have a : (((T.filter (fun j => ¬j<(w*q)^2)).card):ℝ) ≤ (q:ℝ)^2 := by exact_mod_cast (card_filter_le _ _).trans t
    nlinarith only [mul_le_mul_of_nonneg_right a (show 0≤C by linarith)]
  apply le_trans _ (atHeight P (h P s) (le_of_not_gt (mem_filter.mp m).2))
  rw [Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (Nat.cast_le.mpr
    (card_le_card (show rareAt P (w^2) k j ⊆ P j from filter_subset _ _))) (by positivity)) (by positivity)
#print axioms atHeight
#print axioms sparse
end
end GuardMassLocal
