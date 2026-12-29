-- Lean 4.30.0-rc2. A single residue list per joint time, independent of the shell and side.
import GuardSourceGate
namespace GuardSourceGroup
open GuardSourceGate LockGoal Filter Classical IslandLadderLog
noncomputable section

def part (t h : ℕ) := (core h).filter fun x => t≤h ∧ Joint (h/8) t x
def out (t h : ℕ) := LockBudget.residues (part t h) t
def bank (t : ℕ) := (Finset.range (8*(t+1))).biUnion (out t)
def fee (t : ℕ) := ((bank t).card:ℝ)/2^t
def amount (h : ℕ) := ((core h).card:ℝ)/2^h

theorem projected {x t h : ℕ} (p : x∈part t h) : x%2^t∈bank t := by
  obtain ⟨_,_,i,j,a,_,e⟩ := Finset.mem_filter.mp p
  have := StripSigned.floor a
  exact Finset.mem_biUnion.mpr ⟨h,Finset.mem_range.mpr (by omega),Finset.mem_image_of_mem _ p⟩

theorem transfer {t h H r : ℕ} (a : r∈out t h) (b : r∈out t H) : h<H+8 := by
  obtain ⟨x,v,rfl⟩ := Finset.mem_image.mp a
  obtain ⟨y,w,u⟩ := Finset.mem_image.mp b
  have p := Nat.pow_dvd_pow 2 (show t-1≤t by omega)
  apply eight (Finset.mem_filter.mp v).2.2 (Finset.mem_filter.mp w).2.2
  rw [← Nat.mod_mod_of_dvd x p,← u,Nat.mod_mod_of_dvd _ p]

theorem locked (t : ℕ) : LockBudget.Locks (bank (t+1)) t (t+1) := by
  intro x a y b e
  obtain ⟨h,_,g⟩ := Finset.mem_biUnion.mp a
  obtain ⟨H,_,f⟩ := Finset.mem_biUnion.mp b
  obtain ⟨X,v,rfl⟩ := Finset.mem_image.mp g
  obtain ⟨Y,w,rfl⟩ := Finset.mem_image.mp f
  have p := Nat.pow_dvd_pow 2 (Nat.le_succ t)
  rw [Nat.mod_mod_of_dvd _ p,Nat.mod_mod_of_dvd _ p] at e
  rw [Nat.mod_mod,Nat.mod_mod]
  exact (GuardSourceGate.same (Finset.mem_filter.mp v).2.2 (Finset.mem_filter.mp w).2.2 e).2

theorem vertical (M t : ℕ) :
    (∑ h ∈ Finset.range M, ((part t h).card:ℝ)/2^h) ≤ 8*fee t := by
  have q (h : ℕ) (_ : h<M) :
      ((part t h).card:ℝ)/2^h ≤ ((out t h).card:ℝ)/2^t := by
    by_cases e : t≤h
    · have p (x : ℕ) (m : x∈part t h) : 2^h≤x ∧ x<2*2^h := by
        obtain ⟨l,w⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp m).1).1
        exact ⟨w.1.1.1,Finset.mem_range.mp l⟩
      have u := GuardSourceResidue.bound e p (out t h)
      rwa [Finset.filter_true_of_mem (show ∀ x∈part t h, x%2^t∈out t h from fun _ v => Finset.mem_image_of_mem _ v)] at u
    simp [part,e];positivity
  apply le_trans (Finset.sum_le_sum (fun h m => q h (Finset.mem_range.mp m)))
  unfold fee
  rw [← Finset.sum_div,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have e (h : ℕ) : ((out t h).card:ℝ) =
      ∑ r∈bank t, if r∈out t h then (1:ℝ) else 0 := by
    have s : out t h⊆bank t := by
      intro r m
      obtain ⟨x,g,rfl⟩ := Finset.mem_image.mp m
      exact projected g
    rw [← Finset.sum_filter,show (bank t).filter (fun r => r∈out t h)=out t h by
      ext i;simp only [Finset.mem_filter];exact ⟨And.right,fun v => ⟨s v,v⟩⟩]
    simp
  simp_rw [e]
  rw [Finset.sum_comm]
  apply le_trans _ (by simp [mul_comm] : (∑ _r∈bank t, (8:ℝ))≤_)
  apply Finset.sum_le_sum
  intro r _
  let S := (Finset.range M).filter fun h => r∈out t h
  have g : S.card≤8 := by
    by_cases p : S.Nonempty
    · let H := S.min' p
      have f := (Finset.mem_filter.mp (S.min'_mem p)).2
      have z : S ⊆ Finset.Ico H (H+8) := fun i m =>
        Finset.mem_Ico.mpr ⟨Finset.min'_le _ _ m,transfer (Finset.mem_filter.mp m).2 f⟩
      exact (Finset.card_le_card z).trans (by simp)
    simp [Finset.not_nonempty_iff_eq_empty.mp p]
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast g

theorem horizontal {M h : ℕ} (l : 2^128≤h) (u : h<M) :
    amount h ≤ ∑ t ∈ Finset.range M, ((part t h).card:ℝ)/2^h := by
  have v : core h⊆(Finset.range M).biUnion (fun t => part t h) := by
    intro x e
    have g := (Finset.mem_filter.mp (Finset.mem_filter.mp e).1).2
    have f : ¬badAt h x := fun p => g.1.2 (.inl p)
    have r : ¬badAt h (x+1) := fun p => g.1.2 (.inr p)
    have t : 0<step h := Nat.mul_pos (by decide : 0<32768) (Nat.succ_pos _)
    have a : h/8+7*step h≤h := by have := StripSpan.small l;omega
    obtain ⟨i,_,p⟩ := IslandLadderPort.ceiling f t a
    obtain ⟨j,_,q⟩ := IslandLadderPort.ceiling r t a
    have := StripSigned.earlier l f p rfl
    have := StripSigned.earlier l r q rfl
    exact Finset.mem_biUnion.mpr ⟨max i j,Finset.mem_range.mpr (by omega),
      Finset.mem_filter.mpr ⟨e,by omega,i,j,p,q,rfl⟩⟩
  unfold amount
  rw [← Finset.sum_div,← Nat.cast_sum]
  exact div_le_div_of_nonneg_right
    (Nat.cast_le.mpr ((Finset.card_le_card v).trans Finset.card_biUnion_le)) (by positivity)

theorem enough (s : Summable fee) : CollatzGoal.FinalBound := by
  let b := fun h => if 2^128≤h then amount h else 0
  have p : Summable b := by
    apply summable_of_sum_range_le (c:=8*∑' t, fee t)
      (fun h => by unfold b amount;split <;> positivity)
    intro M
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (s.sum_le_tsum (Finset.range M) (fun _ _ => by unfold fee;positivity)) (by norm_num : (0:ℝ)≤8))
    rw [Finset.mul_sum]
    apply le_trans _ (Finset.sum_le_sum (fun t _ => vertical M t))
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro h m
    unfold b;split
    · exact horizontal (by assumption) (Finset.mem_range.mp m)
    exact Finset.sum_nonneg fun _ _ => by positivity
  apply LockGoal.sufficient p
  filter_upwards [eventually_ge_atTop (2^128)] with h v
  rw [GuardSourceMenu.optimal,show b h=amount h from if_pos v]
  unfold amount
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_right₀ (by norm_num) (Nat.le_succ _))

theorem chain {b : ℕ → ℝ} (s : Summable b)
    (v : ∀ᶠ t in atTop, GuardSourceLock.Chain (bank t) t (b t)) : CollatzGoal.FinalBound := by
  apply enough
  apply Summable.of_norm_bounded_eventually s
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [v] with t g
  unfold fee
  rw [Real.norm_of_nonneg (by positivity),div_le_iff₀ (by positivity),mul_comm (b t)]
  apply GuardSourceLock.bound g
  intro r a
  obtain ⟨h,_,j⟩ := Finset.mem_biUnion.mp a
  obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp j
  exact Finset.mem_range.mpr (Nat.mod_lt _ (Nat.two_pow_pos _))
#print axioms locked
#print axioms vertical
#print axioms enough
#print axioms chain
end
end GuardSourceGroup
