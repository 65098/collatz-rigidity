import Std

namespace FirstJoin

def step (value : Nat) : Nat :=
  if value % 2 = 0 then value / 2 else 3 * value + 1

def Walk (path : Nat → Nat) : Prop :=
  ∀ time, path (time + 1) = step (path time)

def FirstContact (source spine : Nat → Nat) (time index : Nat) : Prop :=
  source time = spine index ∧
  ∀ earlier, earlier < time → ∀ pos, source earlier ≠ spine pos

def AboveUntil (source : Nat → Nat) (bound time : Nat) : Prop :=
  ∀ earlier, earlier < time → bound < source earlier

def LandsAfterStart (source : Nat → Nat) (bound target : Nat) : Prop :=
  ∃ time, 0 < time ∧ source time = target ∧ source time ≤ bound ∧
    AboveUntil source bound time

def InHighRun (spine : Nat → Nat) (bound index last : Nat) : Prop :=
  index ≤ last ∧ ∀ pos, index ≤ pos → pos ≤ last → bound < spine pos

variable {source spine : Nat → Nat} {time index last bound : Nat}

theorem crossing_predecessor {value : Nat}
    (high : bound < value) (low : step value ≤ bound) :
    value = 2 * step value := by
  unfold step at *
  split <;> rename_i parity
  · omega
  · simp only [if_neg parity] at low
    omega

theorem same_tail (hs : Walk source) (hx : Walk spine)
    (joined : source time = spine index) (offset : Nat) :
    source (time + offset) = spine (index + offset) := by
  induction offset with
  | zero => exact joined
  | succ offset prev =>
    rw [← Nat.add_assoc, ← Nat.add_assoc, hs, hx, prev]

theorem first_landing_iff_high_run
    (hs : Walk source) (hx : Walk spine)
    (unique : ∀ left right, spine left = spine right → left = right)
    (contact : FirstContact source spine time index)
    (high : bound < spine last) (low : spine (last + 1) ≤ bound) :
    LandsAfterStart source bound (spine (last + 1)) ↔
      AboveUntil source bound time ∧ InHighRun spine bound index last := by
  have tail := same_tail hs hx contact.1
  constructor
  · rintro ⟨arrival, positive, hit, _, before⟩
    cases arrival with
    | zero => omega
    | succ previous =>
      have stepEq : step (source previous) = step (spine last) := by
        rw [← hs, ← hx]
        exact hit
      have lowStep : step (spine last) ≤ bound := by rw [← hx]; exact low
      have prior : source previous = spine last := by
        have sourceLow : step (source previous) ≤ bound := stepEq ▸ lowStep
        have priorEq := crossing_predecessor (before previous (by omega)) sourceLow
        rw [priorEq, stepEq, ← crossing_predecessor high lowStep]
      have order : time ≤ previous := by
        exact Nat.le_of_not_lt (fun earlier => contact.2 previous earlier last prior)
      have align := tail (previous - time)
      rw [show time + (previous - time) = previous by omega, prior] at align
      have idx := unique _ _ align
      refine ⟨fun earlier lt => before earlier (by omega), by omega, ?_⟩
      intro pos start finish
      have eq := tail (pos - index)
      rw [show index + (pos - index) = pos by omega] at eq
      rw [← eq]
      exact before _ (by omega)
  · rintro ⟨before, indexLe, segment⟩
    have position := tail (last + 1 - index)
    rw [show index + (last + 1 - index) = last + 1 by omega] at position
    refine ⟨time + (last + 1 - index), by omega, position, by rw [position]; exact low, ?_⟩
    intro earlier lt
    by_cases pre : earlier < time
    · exact before earlier pre
    · have eq := tail (earlier - time)
      rw [show time + (earlier - time) = earlier by omega] at eq
      rw [eq]
      exact segment _ (by omega) (by omega)

theorem never_lands_iff
    (hs : Walk source) (hx : Walk spine)
    (contact : FirstContact source spine time index) :
    (∀ moment, bound < source moment) ↔
      AboveUntil source bound time ∧ (∀ pos, index ≤ pos → bound < spine pos) := by
  have tail := same_tail hs hx contact.1
  constructor
  · intro allHigh
    refine ⟨fun earlier _ => allHigh earlier, ?_⟩
    intro pos ge
    have eq := tail (pos - index)
    rw [show index + (pos - index) = pos by omega] at eq
    rw [← eq]
    exact allHigh _
  · rintro ⟨before, after⟩ moment
    by_cases early : moment < time
    · exact before moment early
    · have eq := tail (moment - time)
      rw [show time + (moment - time) = moment by omega] at eq
      rw [eq]
      exact after _ (by omega)

def LandsAt (source : Nat → Nat) (bound target : Nat) : Prop :=
  ∃ moment, source moment = target ∧ source moment ≤ bound ∧
    AboveUntil source bound moment

def Visits (source : Nat → Nat) (target : Nat) : Prop :=
  ∃ moment, source moment = target

def LayerBlock (source spine : Nat → Nat) (height start finish : Nat) : Prop :=
  Visits source (spine finish) ∧ ¬ Visits source (spine start) ∧
  (∀ moment, height ≤ source moment) ∧ (∃ moment, source moment < 2 * height)

theorem disjoint_landing_labels {left right : Nat}
    (one : LandsAt source bound left) (two : LandsAt source bound right) :
    left = right := by
  obtain ⟨firstTime, firstHit, firstLow, firstBefore⟩ := one
  obtain ⟨secondTime, secondHit, secondLow, secondBefore⟩ := two
  have eq : firstTime = secondTime := by
    have le := Nat.le_of_not_lt (fun lt => Nat.not_lt_of_ge secondLow (firstBefore _ lt))
    have ge := Nat.le_of_not_lt (fun lt => Nat.not_lt_of_ge firstLow (secondBefore _ lt))
    exact Nat.le_antisymm le ge
  exact firstHit.symm.trans ((congrArg source eq).trans secondHit)

theorem landing_in_layer_block {height start finish : Nat}
    (hs : Walk source) (hx : Walk spine)
    (lowStart : spine start < height)
    (lastExit : ∀ pos, start < pos → height ≤ spine pos)
    (inside : start < index) (upto : index ≤ finish)
    (land : LandsAt source (2 * height - 1) (spine index)) :
    LayerBlock source spine height start finish := by
  obtain ⟨arrival, hit, low, before⟩ := land
  have tail := same_tail hs hx hit
  have noLow : ∀ moment, height ≤ source moment := by
    intro moment
    by_cases pre : moment < arrival
    · have boundAt := before moment pre
      omega
    · have eq := tail (moment - arrival)
      rw [show arrival + (moment - arrival) = moment by omega] at eq
      rw [eq]
      exact lastExit _ (by omega)
  refine ⟨?_, ?_, noLow, ⟨arrival, by omega⟩⟩
  · have reached := tail (finish - index)
    rw [show index + (finish - index) = finish by omega] at reached
    exact ⟨_, reached⟩
  · rintro ⟨moment, visited⟩
    have contradiction := noLow moment
    omega

#print axioms first_landing_iff_high_run
#print axioms never_lands_iff
#print axioms disjoint_landing_labels
#print axioms landing_in_layer_block

end FirstJoin
