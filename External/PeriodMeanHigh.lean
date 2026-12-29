import PeriodMean
import PeriodBand

/-!
Each input can be lost below the cutoff at few clocks by orbit sparsity.
The exceptional count does not require individual upper bounds on the weights.
-/
namespace PeriodMeanHigh
open CrossScale Finset Filter PeriodMoment PeriodPropagation PeriodSpine Q1Retention
noncomputable section

def lost (x N H n : ℕ) : ℝ :=
  ∑ i ∈ range N, if S^[n-i] x < 2^H then v i x else 0

def bad (x N H : ℕ) : Finset ℕ :=
  (Icc N (2*N)).filter fun n => (∑ i ∈ range N, v i x) < 2 * lost x N H n

theorem few {x : ℕ} (p : 0<x) (h : Function.Injective (run x)) (N H : ℕ) :
    (bad x N H).card ≤ 64 * 2 ^ Q3ShellCount.cut H := by
  let A := bad x N H
  let m := 32 * 2 ^ Q3ShellCount.cut H
  let V := ∑ i ∈ range N, v i x
  have c (i : ℕ) (hi : i ∈ range N) :
      (A.filter fun n => S^[n-i] x < 2^H).card ≤ m := by
    apply le_trans _ (PeriodEscape.few p h (A.image fun n => n-i) H)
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

def middle (x n H Y : ℕ) : Finset ℕ :=
  (path x n).filter fun y => 2^H ≤ y ∧ y < Y

#print axioms few
theorem transfer {x n N : ℕ} (p : 0<x) (o : x%2=1) (h : Function.Injective (run x))
    (l : N ≤ n) (H : ℕ) :
    saved * ((∑ i ∈ range N, v i x) - lost x N H n) ≤
      ∑ y ∈ (path x n).filter (fun y => 2^H ≤ y), v n y := by
  let A := (range N).filter fun i => 2^H ≤ S^[n-i] x
  have u : Set.InjOn (fun i => S^[n-i] x) (A : Set ℕ) := by
    intro i a j b e
    have := inj p h e
    have w := mem_range.mp (mem_filter.mp a).1
    have z := mem_range.mp (mem_filter.mp b).1
    omega
  have r : A.image (fun i => S^[n-i] x) ⊆ (path x n).filter (fun y => 2^H ≤ y) := by
    intro y a
    obtain ⟨i,b,rfl⟩ := mem_image.mp a
    obtain ⟨f,g⟩ := mem_filter.mp b
    exact mem_filter.mpr ⟨mem_image.mpr ⟨i,range_mono l f,rfl⟩,g⟩
  have d : (∑ i ∈ range N, v i x) - lost x N H n = ∑ i ∈ A, v i x := by
    unfold lost A
    rw [←sum_sub_distrib,sum_filter]
    apply sum_congr rfl
    intro i _
    by_cases e : S^[n-i] x < 2^H
    · simp [e,not_le.mpr e]
    simp [e,le_of_not_gt e]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg r (fun y _ _ => v_nonneg n y))
  rw [sum_image u,d,mul_sum]
  apply sum_le_sum
  intro i a
  have g := push p o i (n-i)
  rw [Nat.add_sub_of_le ((mem_range.mp (mem_filter.mp a).1).le.trans l)] at g
  exact (mul_le_mul_of_nonneg_right (retained p _ 0 (inj p h).injOn
    (fun _ _ => Nat.zero_le _)) (v_nonneg i x)).trans g

#print axioms transfer
theorem locate {x n N H Y : ℕ} {r : ℝ}
    (p : 0<x) (o : x%2=1) (h : Function.Injective (run x))
    (l : N ≤ n) (u : n ≤ 3*N) (q : 0<r)
    (m : r*N ≤ ∑ i ∈ range N, v i x)
    (a : 2 * lost x N H n ≤ ∑ i ∈ range N, v i x)
    (hi : 4*(2:ℝ)^n ≤ (saved*r/8)*Y) :
    (saved*r/8)*n ≤ ∑ y ∈ middle x n H Y, v n y := by
  let A := (path x n).filter (fun y => 2^H ≤ y)
  have k : A.card ≤ n :=
    (card_filter_le ..).trans (card_image_le.trans (card_range n).le)
  have s := sum_filter_add_sum_filter_not A (fun y => y < Y) (v n)
  have z := saved_pos
  have f := PeriodBand.high (A:=A.filter (fun y => ¬ y < Y))
    (by positivity : 0 < saved*r/8) hi ((card_filter_le ..).trans k)
    (fun y hy => le_of_not_gt (mem_filter.mp hy).2)
  have b : (n:ℝ) ≤ 3*N := by exact_mod_cast u
  have c := mul_le_mul_of_nonneg_left b (mul_pos z q).le
  have g := mul_le_mul_of_nonneg_left m z.le
  have w := mul_le_mul_of_nonneg_left a z.le
  have d := transfer p o h l H
  unfold A at s f
  rw [filter_filter] at s
  unfold middle
  linarith only [c,g,w,d,f,s,show (0:ℝ) ≤ saved*r*n by positivity]

/-- A common exceptional set works for all admissible upper endpoints Y. -/
theorem moving {x : ℕ} (o : x%2=1) (u : x%3≠0) (h : Function.Injective (run x)) :
    ∃ e : ℝ, 0<e ∧ ∀ᶠ N : ℕ in atTop, ∀ H : ℕ,
      (bad x N H).card ≤ 64*2^Q3ShellCount.cut H ∧
      ∀ n ∈ Icc N (2*N) \ bad x N H, ∀ Y : ℕ, 4*(2:ℝ)^n ≤ e*Y →
        e*n ≤ ∑ y ∈ middle x n H Y, v n y := by
  obtain ⟨r,q,b⟩ := PeriodMean.linear o u
  have z := saved_pos
  have p : 0<x := by omega
  refine ⟨saved*r/8,by positivity,?_⟩
  filter_upwards [b] with N m
  intro H
  refine ⟨few p h N H,?_⟩
  intro n hn Y hi
  obtain ⟨w,a⟩ := Finset.mem_sdiff.mp hn
  obtain ⟨l,k⟩ := mem_Icc.mp w
  exact locate p o h l (by omega) q m
    (le_of_not_gt fun d => a (mem_filter.mpr ⟨w,d⟩)) hi

#print axioms locate
#print axioms moving
/-- For a fixed cutoff, injectivity makes a long initial block immune
to low-site deletion at every sufficiently late clock. -/
theorem fixed {x : ℕ} (o : x%2=1) (u : x%3≠0) (h : Function.Injective (run x)) :
    ∃ e : ℝ, 0<e ∧ ∀ H : ℕ, ∀ᶠ n : ℕ in atTop, ∀ Y : ℕ, 4*(2:ℝ)^n ≤ e*Y →
      e*n ≤ ∑ y ∈ middle x n H Y, v n y := by
  obtain ⟨r,q,b⟩ := PeriodMean.linear o u
  have z := saved_pos
  have p : 0<x := by omega
  refine ⟨saved*r/8,by positivity,?_⟩
  intro H
  obtain ⟨M,f⟩ := eventually_atTop.mp b
  obtain ⟨K,g⟩ := eventually_atTop.mp
    ((inj p h).nat_tendsto_atTop.eventually (eventually_ge_atTop (2^H)))
  filter_upwards [eventually_ge_atTop (2*M+2*K+4)] with n l
  intro Y hi
  have a : lost x (n/2) H n = 0 := by
    apply sum_eq_zero
    intro i j
    have := mem_range.mp j
    exact if_neg (not_lt.mpr (g (n-i) (by omega)))
  apply locate p o h (by omega : n/2 ≤ n) (by omega) q (f (n/2) (by omega)) _ hi
  rw [a,mul_zero]
  exact sum_nonneg fun _ _ => v_nonneg _ _

theorem support {x n H Y : ℕ} (o : x%2=1) (l : x ≤ n) :
    middle x n H Y ⊆ period n ∧ (middle x n H Y).card ≤ n :=
  ⟨(filter_subset _ _).trans (PeriodPropagation.sub (by omega) o l),
    (card_filter_le ..).trans (card_image_le.trans (card_range n).le)⟩

#print axioms fixed
#print axioms support
end
end PeriodMeanHigh
