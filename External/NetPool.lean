import NetFinite
namespace NetPool
open Finset Classical CrossScale NetCharge NetSum NetBad NetFinite GateTest
noncomputable section

def dest (t x : ℕ) := run x t
def lump (S : Finset ℕ) (t y : ℕ) := ∑ x ∈ S.filter (fun x => dest t x = y), charge x
def live (J y : ℕ) := 2 < run y J
def score (S : Finset ℕ) (t J : ℕ) :=
  ∑ y ∈ S.image (dest t), if live J y then max (lump S t y) 0 else 0
def pick (S : Finset ℕ) (t J y : ℕ) := live J y ∧ 0 < lump S t y

theorem group (S : Finset ℕ) (t : ℕ) (Q : ℕ → Prop) :
    ∑ x ∈ S, part (fun x => Q (dest t x)) x =
    ∑ y ∈ S.image (dest t), if Q y then lump S t y else 0 := by
  rw [←sum_fiberwise_of_maps_to (g:=dest t) (t:=S.image (dest t))
    (fun x v => mem_image_of_mem _ v)]
  apply sum_congr rfl
  intro y _
  unfold lump
  rw [ite_sum_zero]
  apply sum_congr rfl
  intro x v
  rw [part,(mem_filter.mp v).2]

theorem upper (S : Finset ℕ) (t J : ℕ) {Q : ℕ → Prop} (q : ∀ y, Q y → live J y) :
    ∑ x ∈ S, part (fun x => Q (dest t x)) x ≤ score S t J := by
  rw [group]
  apply sum_le_sum
  intro y _
  by_cases a : Q y
  · rw [if_pos a,if_pos (q y a)]
    exact le_max_left _ _
  rw [if_neg a]
  split
  · exact le_max_right _ _
  exact le_rfl

theorem sharp (S : Finset ℕ) (t J : ℕ) :
    score S t J = ∑ x ∈ S, part (fun x => pick S t J (dest t x)) x := by
  rw [group]
  apply sum_congr rfl
  intro y _
  by_cases a : live J y
  · by_cases b : 0 < lump S t y
    · simp [pick,a,b,max_eq_left b.le]
    simp [pick,a,b,max_eq_right (le_of_not_gt b)]
  simp [pick,a]

theorem closed {x : ℕ} (a : x ≤ 2) (t : ℕ) : run x t ≤ 2 := by
  induction t with
  | zero => exact a
  | succ t ih => rw [run];unfold T;split <;> omega

theorem later (S : Finset ℕ) {t u J K : ℕ} (a : t ≤ u) (b : t+J ≤ u+K) :
    score S u K ≤ score S t J := by
  rw [sharp S u K]
  let Q := fun y => pick S u K (run y (u-t))
  have e (x) : pick S u K (dest u x) = Q (dest t x) := by
    unfold Q dest
    rw [←Clock24.shifted,Nat.add_sub_of_le a]
  simp_rw [e]
  apply upper
  intro y v
  have h := v.1
  unfold live at *
  rw [←Clock24.shifted] at h
  by_contra! c
  have w := closed c (u-t+K-J)
  rw [←Clock24.shifted,Nat.add_sub_of_le (by omega : J≤u-t+K)] at w
  omega

theorem safe (S : Finset ℕ) (t J : ℕ) :
    ∑ x ∈ S, part E x ≤ score S t J := by
  have v : ∀ y, E y → live J y := by
    intro y h
    have g := (NetShift.stable NetBad.stable y J).mpr h
    by_contra! z
    unfold live at z
    exact g.2 (GuardArmDrift.small _ g.1 (by omega))
  have e : (fun x => E (dest t x)) = E := funext fun x => propext (NetShift.stable NetBad.stable x t)
  simpa only [e] using upper S t J v
#print axioms safe
end
end NetPool
