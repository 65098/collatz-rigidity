import ShellFloorDensity
import FloorAtomTail
import NetBad

/-! Only low odd 3-adic units need to be tested. A high odd source cannot
have a low multiple of three as its permanent minimum. -/
namespace ShellBadDensity
open scoped Classical
open Finset Filter Topology CrossScale GateTest Q3ShellCount FloorLaw MinOrdinary
open PeriodPropagation ShellInput ShellFloorDensity CollatzResearch
variable {P : ℕ → Prop} {L H : ℕ}

theorem natural : Tendsto (fun N : ℕ => (badPrefix N:ℝ)/N) atTop (𝓝 (density NetBad.E)) := by
  apply (ScaleLimit.density NetBad.stable).congr
  intro n
  rw [ScaleCount.ratio, NetBad.count]

theorem full (l : 64≤L) (p : ∀ x, 0<x → x<2^L → Converges x) :
    saved * density NetBad.E ≤ 15 * cost L :=
  total l NetBad.stable fun x o h => le_of_not_gt fun t => h.2 (p x o t)

theorem floor (a : ∀ x, P (T x) ↔ P x)
    (p : ∀ x, x%2=1 → x%3≠0 → P x → 2^L ≤ x)
    {b : ℕ} (o : b%2=1) (u : 2^L≤b) (q : P b) (i : ℕ) : 2^L ≤ run b i := by
  apply le_trans _ (FloorAtomTail.min_le b i)
  by_cases d : FloorAtomTail.minimum b%3=0
  · have e := FloorAtom.exceptional (x:=b) (j:=Classical.choose (TimedMinimum.attain b)) d
    rw [Q1Retention.od b o] at e
    exact u.trans e
  apply p _ (FloorAtomTail.unit d).1 d
  have s (j : ℕ) : P (run b j) := by
    induction j with
    | zero => exact q
    | succ j ih => exact (a _).mpr ih
  exact s _

theorem units (l : 64 ≤ L) (a : ∀ x, P (T x) ↔ P x)
    (p : ∀ x, x%2=1 → x%3≠0 → P x → 2^L ≤ x) :
    saved * density P ≤ 15 * cost L := by
  rcases le_or_gt (density P) 0 with e|e
  · exact (mul_nonpos_of_nonneg_of_nonpos saved_pos.le e).trans
      (mul_nonneg (by norm_num) (cost_nonneg L))
  obtain ⟨H,q⟩ := eventually_atTop.mp ((ShellFloorOdd.lower a e).and (eventually_ge_atTop L))
  have v := (q H le_rfl).2
  have r : 0 < (H:ℝ) := by exact_mod_cast (show 0<H by omega)
  have m : ∀ b ∈ band P H, b%2=1 ∧ b<2^(100*H) ∧ ready b ∧ ∀ i, 2^L ≤ run b i := by
    intro b hb
    obtain ⟨h,hh,u⟩ := mem_biUnion.mp hb
    obtain ⟨d,o,w,f⟩ := mem_filter.mp u
    have t := mem_Ico.mp hh
    have low : 2^L ≤ b := (Nat.pow_le_pow_right (by decide : 0<2) (v.trans t.1)).trans (mem_Ico.mp d).1
    exact ⟨o,(mem_Ico.mp d).2.trans_le (Nat.pow_le_pow_right (by decide) t.2), f, floor a p o low w⟩
  have z := (mul_le_mul_of_nonneg_left
    (collect (P:=P) (H:=H) fun h u => (q h u).1) saved_pos.le).trans
      (ShellFloorBand.total (H:=100*H) l m)
  have d : ((241*(100*H)/100+1:ℕ):ℝ) ≤ 242*H := by
    exact_mod_cast (show 241*(100*H)/100+1 ≤ 242*H by omega)
  have t := z.trans (mul_le_mul_of_nonneg_right d (cost_nonneg L))
  apply le_of_mul_le_mul_left _ r
  linarith only [t,mul_nonneg r.le (cost_nonneg L)]

theorem verified (l : 64 ≤ L) (p : ∀ x, x%2=1 → x%3≠0 → x<2^L → Converges x) :
    saved * density NetBad.E ≤ 15 * cost L :=
  units l NetBad.stable fun x o u h => le_of_not_gt fun t => h.2 (p x o u t)

#print axioms natural
#print axioms full
#print axioms units
#print axioms verified
end ShellBadDensity
