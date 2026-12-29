import FloorMeet
import FloorInvariant

/-! A finite repeated-state test for the two disjoint ways of missing 1.
Detection of a nontrivial cycle has no false positives. -/
namespace FloorRepeat
open Finset Filter Topology FloorClock Clock24 CrossScale Q3ShellCount GateTest
variable {x h D B : ℕ}

def seen (x D : ℕ) : Bool :=
  (List.range (D+1)).any fun j => (List.range j).any fun i => run x i == run x j

def table (h : ℕ) := (box h).filter fun x => seen x (limit h) = false
def loops (h : ℕ) := misses h (limit h) \ table h

def cyclic (x : ℕ) := ¬Function.Injective (run x) ∧ ¬Converges x

noncomputable section
open Classical

def free (h : ℕ) := (box h).filter fun x => Function.Injective (run x)
def basin (h : ℕ) := (box h).filter cyclic
def excess (h : ℕ) := table h \ free h
def deficit (h : ℕ) := basin h \ loops h

theorem detect : seen x D = true ↔ ∃ j ≤ D, ∃ i < j, run x i = run x j := by
  simp [seen]

theorem injShift (x j : ℕ) :
    Function.Injective (run x) ↔ Function.Injective (run (run x j)) := by
  constructor
  · intro f i k e
    rw [←shifted,←shifted] at e
    exact Nat.add_left_cancel (f e)
  intro f i k e
  apply f
  rw [←shifted,←shifted,Nat.add_comm j i,Nat.add_comm j k,shifted x i,shifted x k,e]

theorem simple : FloorInvariant.invariant (fun x => Function.Injective (run x)) :=
  fun x _ => injShift x 1

theorem invariant : FloorInvariant.invariant cyclic := by
  intro x _
  exact and_congr (not_congr (injShift x 1)) (not_congr (WordCover.reach x 1))

theorem subset (h : ℕ) : free h ⊆ table h := by
  intro x hx
  obtain ⟨a,b⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨a,?_⟩
  by_contra! q
  obtain ⟨j,_,i,p,e⟩ := detect.mp (by simpa using q : seen x (limit h) = true)
  exact p.ne (b e)

theorem uniform (B : ℕ) : ∃ K, ∀ x ≤ B, ¬Function.Injective (run x) → seen x K = true := by
  have w (x : ℕ) : ∃ n : ℕ, ¬Function.Injective (run x) → seen x n = true := by
    by_cases f : Function.Injective (run x)
    · exact ⟨0,fun h => (h f).elim⟩
    unfold Function.Injective at f
    push Not at f
    obtain ⟨i,j,e,g⟩ := f
    refine ⟨i+j,fun _ => detect.mpr ?_⟩
    rcases g.lt_or_gt with h|h
    · exact ⟨j,by omega,i,h,e⟩
    exact ⟨i,by omega,j,h,e.symm⟩
  choose k q using w
  refine ⟨(range (B+1)).sup k,?_⟩
  intro x hx e
  obtain ⟨j,l,i,t,r⟩ := detect.mp (q x e)
  exact detect.mpr ⟨j,l.trans (le_sup (mem_range.mpr (by omega))),i,t,r⟩

theorem late (B : ℕ) : ∀ᶠ h in atTop, excess h ⊆ FloorMeet.high h B := by
  obtain ⟨K,w⟩ := uniform B
  filter_upwards [eventually_ge_atTop (800*K)] with h l
  intro x hx
  obtain ⟨a,g⟩ := mem_sdiff.mp hx
  obtain ⟨m,n⟩ := mem_filter.mp a
  refine mem_filter.mpr ⟨m,lt_of_not_ge ?_⟩
  intro q
  obtain ⟨s,u,v⟩ := exists_mem_eq_inf'
    (show (range (FloorMeet.early h+1)).Nonempty by simp) (run x)
  have r := Nat.le_of_lt_succ (mem_range.mp u)
  have f : ¬Function.Injective (run (run x s)) :=
    fun z => g (mem_filter.mpr ⟨m,(injShift x s).mpr z⟩)
  obtain ⟨j,p,i,t,e⟩ := detect.mp (w _ (v.ge.trans q) f)
  have d : s+j ≤ limit h := by
    unfold FloorMeet.early FloorMeet.reserve limit at *
    omega
  have y := detect.mpr (show ∃ j ≤ limit h, ∃ i < j, run x i = run x j from
    ⟨s+j,d,s+i,by omega,by rw [shifted,shifted,e]⟩)
  simp [n] at y

theorem small (c : ℕ) : ∀ᶠ h in atTop, c*(excess h).card < 2^h := by
  obtain ⟨B,_,e⟩ := FloorMeet.tight c
  filter_upwards [e,late B] with h q t
  exact (Nat.mul_le_mul_left c (card_le_card t)).trans_lt (q _ le_rfl)

theorem sound (h : ℕ) : loops h ⊆ basin h := by
  intro x hx
  obtain ⟨m,g⟩ := mem_sdiff.mp hx
  obtain ⟨w,n⟩ := mem_filter.mp m
  have d : seen x (limit h) = true := by
    by_contra! q
    exact g (mem_filter.mpr ⟨w,by simpa using q⟩)
  obtain ⟨j,u,i,v,r⟩ := detect.mp d
  refine mem_filter.mpr ⟨w,fun f => v.ne (f r),?_⟩
  intro q
  let t := Nat.find q
  have z : run x t=1 := Nat.find_spec q
  have b : limit h < t :=
    lt_of_not_ge fun l => n (mem_image.mpr ⟨t,mem_range.mpr (by omega),z⟩)
  have y : run x (i+(t-j)) = 1 := by
    rw [shifted,r,←shifted,Nat.add_sub_of_le (by omega : j≤t),z]
  exact Nat.find_min q (by omega : i+(t-j)<t) y

theorem remaining (h : ℕ) : deficit h ⊆ excess h := by
  intro x hx
  obtain ⟨m,g⟩ := mem_sdiff.mp hx
  obtain ⟨w,q,n⟩ := mem_filter.mp m
  have u : x ∈ misses h (limit h) := by
    refine mem_filter.mpr ⟨w,?_⟩
    intro s
    obtain ⟨i,_,r⟩ := mem_image.mp s
    exact n ⟨i,r⟩
  exact mem_sdiff.mpr ⟨by_contra fun p => g (mem_sdiff.mpr ⟨u,p⟩),fun e => q (mem_filter.mp e).2⟩

theorem null_of_small {f : ℕ → ℕ} (a : ∀ c : ℕ, ∀ᶠ h in atTop, c*f h < 2^h) :
    Tendsto (fun h => (f h:ℝ)/2^h) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε p
  obtain ⟨c,q⟩ := exists_nat_gt (1/ε)
  filter_upwards [a c] with h l
  have u : 0<(c:ℝ) := lt_trans (by positivity) q
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)]
  apply lt_trans _ ((one_div_lt p u).mp q)
  rw [div_lt_div_iff₀ (by positivity) u,one_mul,mul_comm]
  exact_mod_cast l

theorem free_error : Tendsto (fun h => ((excess h).card:ℝ)/2^h) atTop (𝓝 0) :=
  null_of_small small

theorem loop_error : Tendsto (fun h => ((deficit h).card:ℝ)/2^h) atTop (𝓝 0) := by
  apply null_of_small
  intro c
  filter_upwards [small c] with h q
  exact (Nat.mul_le_mul_left c (card_le_card (remaining h))).trans_lt q

theorem free_ratio : Tendsto (fun h =>
    ((table h).card:ℝ)/2^h - ((free h).card:ℝ)/2^h) atTop (𝓝 0) := by
  apply free_error.congr'
  filter_upwards with h
  rw [excess,card_sdiff_of_subset (subset h),Nat.cast_sub (card_le_card (subset h)),sub_div]

theorem loop_ratio : Tendsto (fun h =>
    ((basin h).card:ℝ)/2^h - ((loops h).card:ℝ)/2^h) atTop (𝓝 0) := by
  apply loop_error.congr'
  filter_upwards with h
  rw [deficit,card_sdiff_of_subset (sound h),Nat.cast_sub (card_le_card (sound h)),sub_div]

def sparse (A : ℕ → Finset ℕ) : Prop :=
  ∀ c K : ℕ, ∃ h ≥ K, c*(A h).card < 2^h

theorem freeCriterion : sparse table ↔ ∀ x, 0<x → ¬Function.Injective (run x) := by
  constructor
  · intro s x p q
    obtain ⟨c,K,l⟩ := FloorInvariant.lower simple ⟨x,p,q⟩
    obtain ⟨h,u,t⟩ := s c K
    exact t.not_ge ((l h u).trans (Nat.mul_le_mul_left c (card_le_card (subset h))))
  intro g c K
  obtain ⟨h,t,v⟩ := ((eventually_ge_atTop K).and (small c)).exists
  have e : free h = ∅ := eq_empty_of_forall_notMem (by
    intro x hx
    obtain ⟨m,f⟩ := mem_filter.mp hx
    exact g x ((Nat.two_pow_pos _).trans_le (mem_Ico.mp m).1) f)
  exact ⟨h,t,by simpa [excess,e] using v⟩

theorem loopCriterion : sparse loops ↔ ∀ x, 0<x → ¬cyclic x := by
  constructor
  · intro s x p q
    obtain ⟨c,K,l⟩ := FloorInvariant.lower invariant ⟨x,p,q⟩
    obtain ⟨J,g⟩ := eventually_atTop.mp (small (2*c))
    obtain ⟨h,u,t⟩ := s (2*c) (J+K)
    have v := (Nat.mul_le_mul_left (2*c) (card_le_card (remaining h))).trans_lt (g h (by omega))
    have b : 2^h ≤ c*(basin h).card := l h (by omega)
    have e : (basin h).card = (loops h).card + (deficit h).card := by
      rw [deficit,card_sdiff_of_subset (sound h),Nat.add_sub_of_le (card_le_card (sound h))]
    rw [e,Nat.mul_add] at b
    rw [Nat.mul_assoc] at t v
    omega
  intro g c K
  have e : loops K = ∅ := eq_empty_of_forall_notMem (by
    intro x hx
    obtain ⟨m,f⟩ := mem_filter.mp (sound K hx)
    exact g x ((Nat.two_pow_pos _).trans_le (mem_Ico.mp m).1) f)
  exact ⟨K,le_rfl,by rw [e,card_empty,mul_zero];positivity⟩

theorem criterion : sparse table ∧ sparse loops ↔ ∀ x, 0<x → Converges x := by
  rw [freeCriterion,loopCriterion]
  constructor
  · rintro ⟨a,b⟩ x p
    exact by_contra fun n => b x p ⟨a x p,n⟩
  intro g
  refine ⟨?_,fun x p c => c.2 (g x p)⟩
  intro x p f
  obtain ⟨i,e⟩ := g x p
  have y : run x (i+2) = run x i := by rw [shifted,e];rfl
  have := f y
  omega

#print axioms free_ratio
#print axioms loop_ratio
#print axioms freeCriterion
#print axioms loopCriterion
#print axioms criterion
end
end FloorRepeat
