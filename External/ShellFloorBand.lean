import ShellFloorLift
import ShellFloorFirst
import Q1HitClock

/-! Charge each occupied odd clock only once, even across different minima. -/
namespace ShellFloorBand
open Finset CrossScale Clock24 MinOrdinary MinArrival MinThreshold MinDrift MinRadius
open Q1Retention PeriodPropagation ShellInput
variable {H L A : ℕ} {B : Finset ℕ}

theorem nonneg (L : ℕ) : 0 ≤ cost L := by
  have := NearMix.base_pos.trans_le NearMix.le_C
  have := ShellSharp.rate_pos
  have := ShellSum.nonneg
  unfold cost
  positivity

theorem clocks (l : 64≤L) {j : ℕ → ℕ}
    (q : ∀ b ∈ B, b%2=1 ∧ first b (j b) ∧ 2^L ≤ run b (j b)) :
    saved*(∑ b ∈ B, 1/(b:ℝ)) ≤ ((B.image (fun b => odds b (j b))).card:ℝ)*cost L := by
  let k := fun b => odds b (j b)
  rw [←sum_fiberwise_of_maps_to (g:=k) (t:=B.image k) (fun b h => mem_image_of_mem _ h),
    mul_sum,←nsmul_eq_mul,←sum_const]
  apply sum_le_sum
  intro n _
  apply ShellFloorFirst.total (n:=fun _ => n) (y:=fun b => run b (j b)) l
  intro b hb
  obtain ⟨m,e⟩ := mem_filter.mp hb
  obtain ⟨o,f,v⟩ := q b m
  subst n
  refine ⟨o,ShellFloorLift.first o f,v,?_,?_⟩
  · intro i
    rw [←shifted]
    exact f.1 _
  intro i _
  obtain ⟨d,_,t⟩ := reach b (by omega) i
  rw [←t]
  exact f.1 _

theorem onTimeBound {b j : ℕ} (o : b%2=1) (u : b<2^H) (t : onTime b j) :
    odds b j ≤ 241*H/100 := by
  have r : (100:ℝ)*(odds b j) ≤ 241*H := by
    linarith only [Q1HitClock.logBound (by omega : 0<b) u,t.2.1,Nat.cast_nonneg (α:=ℝ) H]
  have e : 100*odds b j ≤ 241*H := by exact_mod_cast r
  omega

theorem total (l : 64≤L)
    (q : ∀ b ∈ B, b%2=1 ∧ b<2^H ∧ ready b ∧ ∀ i, 2^L ≤ run b i) :
    saved*(∑ b ∈ B, 1/(b:ℝ)) ≤ ((241*H/100+1:ℕ):ℝ)*cost L := by
  have a : ∀ b ∈ B, ∃ j, first b j ∧ onTime b j := by
    intro b hb
    obtain ⟨j,f,_,_,w⟩ := (q b hb).2.2.1
    exact ⟨j,f,w⟩
  choose! j f w using a
  apply (clocks (j:=j) l (fun b hb => ⟨(q b hb).1,f b hb,(q b hb).2.2.2 _⟩)).trans
  apply mul_le_mul_of_nonneg_right _ (nonneg _)
  apply Nat.cast_le.mpr
  apply le_trans _ (card_range (241*H/100+1)).le
  apply card_le_card
  intro n hn
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hn
  exact mem_range.mpr (Nat.lt_succ_of_le (onTimeBound (q b hb).1 (q b hb).2.1 (w b hb)))

#print axioms clocks
#print axioms total
end ShellFloorBand
