import EventualLate
import ShellFloorOdd
import EventualLateWindow
import EventualDensity
import EventualFloorFlow
import FloorAtoms
import NetBad

/-! Laws for clocks chosen beyond the permanent-minimum deadline. -/
namespace EventualLateLaw
open scoped Classical
open Finset Filter Topology FloorLaw Q3ShellCount MinOrdinary FloorAtomTail
open CrossScale GateTest EventualFloorFlow
noncomputable section
variable {N : ℕ} {t : ℕ → ℕ}

def error (h : ℕ) :=
  ((TimedPrefix.initial (fun x => ¬ready x) (2^(h+1))).card:ℝ) / 2^h

theorem small : Tendsto error atTop (𝓝 0) := by
  have a : Tendsto (fun h : ℕ => (2:ℕ)^(h+1)) atTop atTop :=
    tendsto_atTop.2 fun n => (eventually_ge_atTop n).mono fun h e =>
      (show n ≤ h+1 by omega).trans Nat.lt_two_pow_self.le
  have u := MinDensity.joint
  unfold TimedPrefix.sparse at u
  have v := (u.comp a).const_mul 2
  rw [mul_zero] at v
  apply v.congr'
  filter_upwards with h
  simp only [Function.comp_apply,error]
  push_cast
  rw [pow_succ (2:ℝ)]
  ring

theorem compare {P Q : ℕ → Prop} {h : ℕ}
    (a : ∀ x ∈ box h, ready x → P x → Q x) :
    freq P h ≤ freq Q h + error h := by
  have s : (box h).filter P ⊆ (box h).filter Q ∪
      TimedPrefix.initial (fun x => ¬ready x) (2^(h+1)) := by
    intro x hx
    obtain ⟨b,p⟩ := mem_filter.mp hx
    by_cases r : ready x
    · exact mem_union_left _ (mem_filter.mpr ⟨b,a x b r p⟩)
    obtain ⟨l,u⟩ := mem_Ico.mp b
    apply mem_union_right
    exact ShellFloorOdd.initial (Q:=fun x => ¬ready x) ((Nat.two_pow_pos _).trans_le l) u r
  rw [freq,freq,error,←add_div,←Nat.cast_add]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr
    ((card_le_card s).trans (card_union_le ..))) (by positivity)

def rate (N : ℕ) (t : ℕ → ℕ) (h : ℕ) :=
  freq (fun x => high N (run x (t h))) h

open EventualLate (late)

theorem transfer {P : ℕ → ℕ → Prop}
    (e : ∀ᶠ h in atTop, ∀ x ∈ box h, ready x → (P h x ↔ late N x)) :
    Tendsto (fun h => freq (P h) h) atTop (𝓝 (density (late N))) := by
  have u := law (EventualLate.stable N)
  have l := u.sub small
  have r := u.add small
  rw [sub_zero] at l
  rw [add_zero] at r
  apply l.squeeze' r
  · filter_upwards [e] with h a
    rw [sub_le_iff_le_add]
    exact EventualLateLaw.compare fun x b q => (a x b q).mpr
  filter_upwards [e] with h a
  exact EventualLateLaw.compare fun x b q => (a x b q).mp

theorem limit (N : ℕ) (v : ∀ h, 5*(h+1) ≤ t h) :
    Tendsto (rate N t) atTop (𝓝 (density (late N))) := by
  obtain ⟨H,d⟩ := EventualLate.uniform N
  apply transfer (P:=fun h x => high N (run x (t h)))
  filter_upwards [eventually_ge_atTop H] with h l
  exact fun x b q => d h l x b q _ (v h)

theorem gain (N : ℕ) (v : ∀ h, 5*(h+1) ≤ t h) :
    Tendsto (fun h => rate N t h - freq (high N) h) atTop
      (𝓝 (density (late N) - EventualDensity.value (high N))) :=
  (limit N v).sub (EventualDensity.shell (EventualFloorFlow.stable N))

theorem positive (a : ∃ x, 0<x ∧ late N x) : 0 < density (late N) :=
  lower_bound (EventualLate.stable N) a

theorem two (x : ℕ) : late 2 x ↔ NetBad.E x := by
  have w (i : ℕ) : NetBad.E (run x i) ↔ NetBad.E x := by
    induction i with
    | zero => rfl
    | succ i ih => exact (NetBad.stable _).trans ih
  constructor
  · rintro ⟨i,q⟩
    apply (w i).mp
    exact ⟨lt_of_lt_of_le (by decide : 0<2) (q.trans (min_le _ 0)),fun ⟨j,u⟩ =>
      absurd (q.trans (min_le _ j)) (by rw [u];decide)⟩
  intro h
  refine ⟨0,?_⟩
  change 2 ≤ minimum x
  have z := w (Classical.choose (TimedMinimum.attain x))
  have d : NetBad.E (minimum x) := z.mpr h
  have p := d.1
  have q : minimum x ≠ 1 := fun e => d.2 ⟨0,e⟩
  omega

theorem zero : density (late 2) = 0 ↔ ∀ x, 0<x → Converges x := by
  constructor
  · intro e x p
    by_contra g
    exact (positive (N:=2) ⟨x,p,(two x).mpr ⟨p,g⟩⟩).ne' e
  intro h
  have n (x : ℕ) : ¬late 2 x := fun u =>
    ((two x).mp u).2 (h x ((two x).mp u).1)
  simp [density,NetSum.net,NetSum.part,n]

theorem criterion (v : ∀ h, 5*(h+1) ≤ t h) :
    Tendsto (rate 2 t) atTop (𝓝 0) ↔ ∀ x, 0<x → Converges x := by
  rw [←zero]
  exact ⟨fun p => tendsto_nhds_unique (limit 2 v) p, fun e => e ▸ limit 2 v⟩

def finiteRate (N : ℕ) (t : ℕ → ℕ) (h : ℕ) :=
  freq (fun x => ∀ i ≤ h, N ≤ run x (t h + i)) h

theorem window (N : ℕ) (v : ∀ h, 5*(h+1) ≤ t h) :
    Tendsto (finiteRate N t) atTop (𝓝 (density (late N))) := by
  obtain ⟨H,d⟩ := EventualLate.window N
  apply transfer (P:=fun h x => ∀ i ≤ h, N ≤ run x (t h+i))
  filter_upwards [eventually_ge_atTop H] with h l
  exact fun x b q => (d h l x b q _ (v h)).symm

theorem finiteGain (N : ℕ) (v : ∀ h, 5*(h+1) ≤ t h) :
    Tendsto (fun h => finiteRate N t h - freq (high N) h) atTop
      (𝓝 (density (late N) - EventualDensity.value (high N))) :=
  (window N v).sub (EventualDensity.shell (EventualFloorFlow.stable N))

theorem finiteCriterion (v : ∀ h, 5*(h+1) ≤ t h) :
    Tendsto (finiteRate 2 t) atTop (𝓝 0) ↔ ∀ x, 0<x → Converges x := by
  rw [←zero]
  exact ⟨fun p => tendsto_nhds_unique (window 2 v) p, fun e => e ▸ window 2 v⟩

#print axioms positive
#print axioms gain
#print axioms criterion
#print axioms finiteGain
#print axioms finiteCriterion
end
end EventualLateLaw
