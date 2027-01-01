import RightEntropy
import PeriodSite
import ShellSharp
import PeriodMeanHigh
namespace RightEntropy
open Finset Real Clock24 CrossScale Q1SparseRun Q1Retention PeriodMoment PeriodMeanHigh
noncomputable section
open scoped Classical
variable {h x : ℕ}

theorem level {E : Finset ℕ} (u : ∀ z∈E, z<2^(h+1))
    (b : ∀ z∈E, 2^h ≤ run z (h+1)) :
    (E.card:ℝ) * √((h:ℝ)+2) ≤ cost*rate^h := by
  have ok : ∃ j, 2^h ≤ (3:ℕ)^j :=
    ⟨h,Nat.pow_le_pow_left (by decide) h⟩
  let j := Nat.find ok
  have l : j ≤ h := Nat.find_min' ok (Nat.pow_le_pow_left (by decide) h)
  let f := fun z => odds z (h+1)
  have z (v t : ℕ) : odds v t ≤ t := by
    induction t with
    | zero => exact le_rfl
    | succ n ih => rw [odds]; omega
  have cov : ∀ v∈E, f v ∈ Ico j (h+2) := by
    intro v hv
    exact mem_Ico.mpr ⟨Nat.find_min' ok ((b v hv).trans (PeriodSite.endpoint (u v hv)).le),
      Nat.lt_succ_of_le (z v _)⟩
  apply le_trans _ (bill (Nat.find_spec ok) (Nat.le_succ_of_le l))
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have e : E.card = ∑ k ∈ Ico j (h+2), (E.filter fun v => f v=k).card := by
    simpa using (sum_fiberwise_of_maps_to cov (fun _ => (1:ℕ))).symm
  rw [e,Nat.cast_sum]
  apply sum_le_sum
  intro k _
  apply Nat.cast_le.mpr
  rw [←GuardSourceBinomial.exactCount 0 0]
  simp only [←sum_filter,sum_const,smul_eq_mul,mul_one]
  apply card_le_card
  intro v hv
  obtain ⟨hv,eq⟩ := mem_filter.mp hv
  exact mem_filter.mpr ⟨mem_range.mpr (u v hv),by simpa [GuardSourceBinomial.delta,f,odds] using eq⟩

theorem step (g : Function.Injective (run x)) (h : ℕ) :
    ((RecordEarly.spine x (h+1)).card:ℝ) * √((h:ℝ)+2) ≤
    (RecordEarly.spine x h).card * √((h:ℝ)+2) + cost*rate^h := by
  let U := RecordEarly.spine x (h+1)
  let E := U.filter fun z => 2^h ≤ run z (h+1)
  have a := level (h:=h) (E:=E)
    (fun z hz => (mem_Ico.mp (mem_filter.mp (mem_filter.mp hz).1).1).2)
    (fun z hz => (mem_filter.mp hz).2)
  have s : (U \ E).card ≤ (RecordEarly.spine x h).card := by
    apply card_le_card_of_injOn (fun z => run z (h+1))
    · intro z hz
      obtain ⟨a,b⟩ := mem_sdiff.mp hz
      obtain ⟨u,j,t⟩ := mem_filter.mp a
      exact mem_filter.mpr ⟨mem_Ico.mpr
        ⟨Q1SparseRun.positive z (mem_Ico.mp u).1 _,
          lt_of_not_ge fun e => b (mem_filter.mpr ⟨a,e⟩)⟩,j+(h+1),by rw [Clock24.shifted,t]⟩
    intro z hz w hw e
    obtain ⟨j,t⟩ := (mem_filter.mp (mem_sdiff.mp hz).1).2
    obtain ⟨i,q⟩ := (mem_filter.mp (mem_sdiff.mp hw).1).2
    dsimp at e
    rw [t,q,←Clock24.shifted,←Clock24.shifted] at e
    rw [t,q,Nat.add_right_cancel (g e)]
  have d := card_sdiff_add_card_eq_card (show E ⊆ U from filter_subset ..)
  change (U.card:ℝ)*_ ≤ _
  rw [←d,Nat.cast_add,add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr s) (by positivity)) a

theorem whole (g : Function.Injective (run x)) (h : ℕ) :
    ((RecordEarly.spine x h).card:ℝ) * √((h:ℝ)+1) ≤ 20 * cost * rate^h := by
  induction h with
  | zero =>
    have t := cost_pos
    simp [RecordEarly.spine]
    positivity
  | succ h ih =>
    push_cast
    rw [show (h:ℝ)+1+1=h+2 by ring]
    apply (step g h).trans
    have w : √((h:ℝ)+2) ≤ (29/20) * √((h:ℝ)+1) := by
      rw [sqrt_le_left (by positivity),mul_pow,sq_sqrt (by positivity)]
      linarith [(Nat.cast_nonneg (α:=ℝ) h)]
    rw [pow_succ]
    have a := mul_le_mul_of_nonneg_left w (Nat.cast_nonneg (RecordEarly.spine x h).card)
    have t := cost_pos
    have r := rpos
    have b := mul_le_mul_of_nonneg_left rate_large (show 0 ≤ cost*rate^h by positivity)
    linarith only [a,ih,b]
#print axioms whole
theorem low (p : 0<x) (h : Function.Injective (run x)) (A : Finset ℕ) (H : ℕ) :
    (A.filter fun i => S^[i] x < 2^H).card ≤ (RecordEarly.spine x H).card := by
  apply card_le_card_of_injOn (fun i => S^[i] x)
  · intro i hi
    obtain ⟨d,_,e⟩ := reach x p i
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨orbitPos x p i,(mem_filter.mp hi).2⟩,d,e.symm⟩
  exact (inj p h).injOn
open PeriodSpine PeriodPropagation in
theorem count {x : ℕ} (p : 0<x) (h : Function.Injective (run x)) (N H : ℕ) :
    (bad x N H).card ≤ 2 * (RecordEarly.spine x H).card := by
  let A := bad x N H
  let m := (RecordEarly.spine x H).card
  let V := ∑ i ∈ range N, v i x
  have c (i : ℕ) (hi : i ∈ range N) :
      (A.filter fun n => S^[n-i] x < 2^H).card ≤ m := by
    apply le_trans _ (low p h (A.image fun n => n-i) H)
    apply card_le_card_of_injOn (fun n => n-i)
    · intro n a
      obtain ⟨u,b⟩ := mem_filter.mp a
      exact mem_filter.mpr ⟨mem_image.mpr ⟨n,u,rfl⟩,b⟩
    intro a ha b hb e
    have u := (mem_Icc.mp (mem_filter.mp (mem_filter.mp ha).1).1).1
    have w := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hb).1).1).1
    have := mem_range.mp hi
    dsimp only at e
    omega
  have l : (∑ n ∈ A, lost x N H n) ≤ (m:ℝ)*V := by
    unfold lost
    rw [sum_comm]
    unfold V
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    rw [←sum_filter,sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (c i hi)) (v_nonneg i x)
  by_cases a : A.Nonempty
  · have t : (∑ _ ∈ A, V) < ∑ n ∈ A, 2 * lost x N H n :=
      sum_lt_sum_of_nonempty a (fun n hn => (mem_filter.mp hn).2)
    rw [sum_const,nsmul_eq_mul,←mul_sum] at t
    have q : (A.card:ℝ) < 2 * (m:ℝ) := by
      have pos : 0 ≤ V := sum_nonneg (fun _ _ => v_nonneg _ _)
      apply lt_of_mul_lt_mul_right _ pos
      rw [mul_assoc]
      exact t.trans_le (mul_le_mul_of_nonneg_left l (by norm_num))
    have g : A.card < 2*m := by exact_mod_cast q
    change A.card ≤ _
    unfold m at g
    omega
  · change A.card ≤ _
    rw [not_nonempty_iff_eq_empty.mp a]
    simp

theorem few (a : 0<x) (g : Function.Injective (run x)) (N H : ℕ) :
    ((bad x N H).card:ℝ) ≤ 40 * cost * ((2:ℝ)^alpha)^H / √((H:ℝ)+1) := by
  rw [le_div_iff₀ (by positivity),←entropy]
  have c := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr (count a g N H))
    (show 0≤√((H:ℝ)+1) by positivity)
  push_cast at c
  linarith only [whole g H,c]

#print axioms few
end
end RightEntropy
