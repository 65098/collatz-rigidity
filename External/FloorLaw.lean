import FloorCanonical
import ScaleLimit

/-! Natural density of each coalescence class and its recovery from the
finite asynchronous label. -/
namespace FloorLaw
open Finset Filter Topology Classical CrossScale Q3ShellCount FloorCanonical
noncomputable section

def density (P : ℕ → Prop) := 2*NetSum.net P / ScaleLog.D
def freq (P : ℕ → Prop) (h : ℕ) := (((box h).filter P).card:ℝ)/2^h

theorem law {P : ℕ → Prop} (a : ∀ x, P (T x) ↔ P x) :
    Tendsto (freq P) atTop (𝓝 (density P)) := by
  have g : Tendsto (fun h : ℕ => 2^h : ℕ → ℕ) atTop atTop :=
    tendsto_atTop.2 (fun n => (eventually_ge_atTop n).mono fun _ e => e.trans Nat.lt_two_pow_self.le)
  have t := (ScaleLimit.density a).comp g
  have u := ((t.comp (tendsto_add_atTop_nat 1)).const_mul 2).sub t
  rw [show 2*(2*NetSum.net P/ScaleLog.D) - 2*NetSum.net P/ScaleLog.D = density P
    by unfold density; ring] at u
  apply u.congr'
  filter_upwards with h
  simp only [Function.comp_apply,ScaleCount.ratio,freq,box]
  rw [←NetCount.split P (show 2^h ≤ (2:ℕ)^(h+1) from
    Nat.pow_le_pow_right (by decide) (by omega))]
  push_cast
  field_simp
  ring

theorem stable (x : ℕ) : least (T x) = least x := by
  by_cases p : 0<x
  · exact (eq_iff (GateTest.pos x 1 p) p).mpr ⟨0,1,rfl⟩
  rw [show x=0 by omega]
  rfl

def mass (y : ℕ) := density fun x => least x = y
def μ (h y : ℕ) := freq (fun x => label h x = y) h

theorem compare {P Q : ℕ → Prop} {h : ℕ}
    (a : ∀ x ∈ box h, x ∉ FloorMeet.exceptional h → P x → Q x) :
    freq P h ≤ freq Q h + ((FloorMeet.exceptional h).card:ℝ)/2^h := by
  have t : (box h).filter P ⊆ (box h).filter Q ∪ FloorMeet.exceptional h := by
    intro x hx
    obtain ⟨b,p⟩ := mem_filter.mp hx
    by_cases e : x ∈ FloorMeet.exceptional h
    · exact mem_union.mpr (.inr e)
    exact mem_union.mpr (.inl (mem_filter.mpr ⟨b,a x b e p⟩))
  rw [freq,freq,←add_div,←Nat.cast_add]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr ((card_le_card t).trans
    (card_union_le ..))) (by positivity)

theorem subset_law (P : ℕ → Prop) :
    Tendsto (fun h => freq (fun x => P (label h x)) h) atTop
      (𝓝 (density fun x => P (least x))) := by
  have t := law (P:=fun x => P (least x)) (by intro x; dsimp; rw [stable])
  have l := t.sub FloorMeet.null
  have r := t.add FloorMeet.null
  rw [sub_zero] at l
  rw [add_zero] at r
  apply l.squeeze' r
  · filter_upwards with h
    rw [sub_le_iff_le_add]
    exact compare (by intro x b e; rw [FloorCanonical.exact b e]; exact id)
  filter_upwards with h
  exact compare (by intro x b e; rw [FloorCanonical.exact b e]; exact id)

theorem point (y : ℕ) : Tendsto (fun h => μ h y) atTop (𝓝 (mass y)) :=
  subset_law fun z => z = y

theorem nonneg (h y : ℕ) : 0 ≤ μ h y := by unfold μ freq; positivity

theorem positive (y : ℕ) : 0 ≤ mass y :=
  ge_of_tendsto (point y) (Eventually.of_forall fun h => nonneg h y)

theorem finite (h : ℕ) (S : Finset ℕ) :
    (∑ y ∈ S, μ h y) = freq (fun x => label h x ∈ S) h := by
  unfold μ freq
  rw [←sum_div]
  congr 1
  have e (P : ℕ → Prop) : (((box h).filter P).card:ℝ) =
      ∑ x ∈ box h, if P x then (1:ℝ) else 0 := by simp
  simp_rw [e]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  split <;> rename_i z
  · rw [sum_eq_single_of_mem (label h x) z]
    · simp
    intro b _ n
    exact if_neg (Ne.symm n)
  apply sum_eq_zero
  intro b hb
  exact if_neg (by rintro rfl; exact z hb)

theorem atMost (h : ℕ) (S : Finset ℕ) : (∑ y ∈ S, μ h y) ≤ 1 := by
  rw [finite]
  suffices ∀ P : ℕ → Prop, freq P h ≤ 1 from this _
  intro P
  rw [freq,div_le_one (by positivity)]
  exact_mod_cast (card_le_card (filter_subset P (box h))).trans (FloorZeroOne.size h).le

#print axioms point
#print axioms finite
end
end FloorLaw
