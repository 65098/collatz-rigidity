-- Lean 4.30.0-rc2. A common gap for all lower thresholds and a shared good clock.
import PeriodWindow
import Q3LastVisit
namespace Q3BlockPick
open Finset Classical PeriodWindow Q3LastVisit
noncomputable section

theorem blank (S : Finset ℕ) {B r m : ℕ} (h : S.card≤B) (size : (B+1)*r≤m) :
    ∃ a≤m,a+r≤m ∧ ∀ j,a<j → j≤a+r → j∉S := by
  by_contra! q
  let A := range (B+1)
  have sel (i) (I : i∈A) : ∃ j,i*r<j ∧ j≤ i*r+r ∧ j∈S := by
    have l : (i+1)*r≤m := (Nat.mul_le_mul_right r (mem_range.mp I)).trans size
    rw [Nat.succ_mul] at l
    exact q _ (by omega : i*r≤m) l
  choose! f g u v using sel
  have le (i) (I : i∈A) (j) (J : j∈A) (e : f i=f j) : j≤ i := by
    by_contra! t
    have b := Nat.mul_le_mul_right r t
    change (i+1)*r≤j*r at b
    rw [Nat.succ_mul] at b
    have := u i I
    have := g j J
    omega
  have inj : Set.InjOn f A := fun i I j J e => (le j J i I e.symm).antisymm (le i I j J e)
  have c : A.image f ⊆ S := by
    intro x X
    obtain ⟨i,I,rfl⟩ := mem_image.mp X
    exact v i I
  have := (card_le_card c).trans h
  rw [card_image_of_injOn inj,show A=range (B+1) from rfl,card_range] at this
  omega

theorem shared (T : ℕ → ℕ) (x H B r m : ℕ)
    (h : ((range (m+1)).filter (fun j => T^[j] x≤H)).card≤B)
    (size : (B+1)*r≤m) :
    ∃ a≤m,a+r≤m ∧ ∀ L,x≤L → L≤H →
      ∃ i≤a,T^[i] x∈gate T (Iic L) r ∧
        ∀ j,i<j → j≤a+r → L<T^[j] x := by
  obtain ⟨a,p,b,g⟩ := blank _ h size
  refine ⟨a,p,b,?_⟩
  intro L l w
  let S := (range (a+1)).filter fun j => T^[j] x≤L
  have e : S.Nonempty := ⟨0,mem_filter.mpr ⟨mem_range.mpr (by omega),l⟩⟩
  let i := S.max' e
  obtain ⟨d,u⟩ := mem_filter.mp (show i∈S from max'_mem _ _)
  have k := mem_range.mp d
  have v (j) (t : i<j) (y : j≤a+r) : L<T^[j] x := by
    by_contra! z
    by_cases A : a<j
    · exact g j A y (mem_filter.mpr ⟨mem_range.mpr (by omega),z.trans w⟩)
    have : j≤ i := le_max' S _ (mem_filter.mpr ⟨mem_range.mpr (by omega),z⟩)
    omega
  refine ⟨i,by omega,mem_filter.mpr ⟨mem_Iic.mpr u,?_⟩,v⟩
  intro j J R
  rw [←Function.iterate_add_apply,mem_Iic]
  exact (v _ (by omega) (by omega)).not_ge

theorem pick (N : ℕ) (E : ℕ → ℝ) (p : ∀ n,0≤E n) :
    ∃ n∈good N, ((N:ℝ)+1)*E n≤2*∑ j∈Icc N (2*N),E j := by
  have b := PeriodWindow.many N
  obtain ⟨n,t,u⟩ := exists_min_image (good N) E (card_pos.mp (by omega))
  refine ⟨n,t,?_⟩
  have v := (sum_le_sum u).trans (sum_le_sum_of_subset_of_nonneg
    (show good N ⊆ Icc N (2*N) from filter_subset ..) (fun j _ _ => p j))
  rw [sum_const,nsmul_eq_mul] at v
  have w : (N:ℝ)+1≤2*(good N).card := by exact_mod_cast b
  apply (mul_le_mul_of_nonneg_right w (p n)).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left v (by norm_num)
#print axioms blank
#print axioms shared
#print axioms pick
end
end Q3BlockPick
