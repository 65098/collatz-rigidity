import FloorBitsShadow
import FloorDefectTop

/-! The original transported expression for the defective label,
including its exact single correction at the top bit. -/
namespace FloorShadowDefect
open FloorBitsShadow Finset FloorRoot FloorBitsPrefix FloorDefect CrossScale Classical
noncomputable section
variable {r h p : ℕ}

theorem child (f : ℕ → ℝ) (l : r<h) (m : p<2^r) {a : ℕ} (e : a≤1) :
    avg (fun x => f (run x r)) h (r+1) (p+2^r*a) = branch f h r p a := by
  have y : p+2^r*a < 2^(r+1) := by
    rw [pow_succ]
    have := Nat.mul_le_mul_left (2^r) e
    omega
  have t : 2*2^(h-r-1) = 2^(h-r) := by
    rw [←pow_succ',Nat.sub_add_cancel (by omega : 1≤h-r)]
  rw [FloorBitsPrefix.prefix _ l y,branch,show h-r.succ=h-r-1 by omega,t]
  congr 1
  apply sum_congr rfl
  intro j _
  rw [show p+2^r*a+2^(r+1)*j=p+2^r*(2*j+a) by rw [pow_succ];ring]
  rw [(DeepFork.shadow ..).2,target]

theorem transport (f : ℕ → ℝ) (l : r<h) :
    energy f h r = B (fun x => f (run x r)) h r := by
  unfold B energy
  congr 1
  apply sum_congr rfl
  intro p hp
  have e := child f l (mem_range.mp hp) (by decide : 0≤1)
  have o := child f l (mem_range.mp hp) (le_refl 1)
  simp only [mul_zero,add_zero,mul_one] at e o
  rw [e,o]

theorem shifted (l : r<h) :
    energy (indicator (Hits 5)) h r = FloorBits.B (FloorDefectTop.shiftedColor h r) h r := by
  rw [transport _ l,FloorDefectTop.shiftedColor,FloorBitsShadow.bit]
  rfl

theorem level (p : 2≤h) (l : r<h) :
    energy (indicator (Hits 5)) h r = FloorBits.B (color h) h r +
      if r=h-1 then 1/(2:ℝ)^(h+1) else 0 := by
  rw [shifted l]
  split
  · rename_i e
    rw [e]
    exact FloorDefectTop.correction p
  rw [FloorDefectTop.stable p (by omega : r<h-1),add_zero]

theorem total (p : 2≤h) :
    (∑ r ∈ range h, energy (indicator (Hits 5)) h r) =
      (∑ r ∈ range h, FloorBits.B (color h) h r) + 1/(2:ℝ)^(h+1) :=
  (sum_congr rfl (fun _ h => shifted (mem_range.mp h))).trans (FloorDefectTop.total p)

theorem variance (p : 2≤h) :
    (∑ r ∈ range h, energy (indicator (Hits 5)) h r) =
      (color h).card/(2:ℝ)^h*(1-(color h).card/(2:ℝ)^h)+1/(2:ℝ)^(h+1) := by
  rw [total p,FloorBits.total (show color h ⊆ Q3ShellCount.box h from filter_subset ..)]

theorem persistent :
    ∃ ε : ℝ, 0 < ε ∧ ∃ L : ℕ, ∀ h ≥ L,
      ε ≤ ∑ r ∈ range h, energy (indicator (Hits 5)) h r := by
  obtain ⟨ε,e,L,f⟩ := FloorDefect.persistent
  refine ⟨ε,e,L+2,?_⟩
  intro h l
  rw [total (by omega : 2≤h)]
  exact (f h (by omega)).trans (le_add_of_nonneg_right (by positivity))

theorem every (l : r<h) :
    energy (indicator (Hits 5)) h r = FloorBits.B (color h) h r +
      if 2≤h ∧ r=h-1 then 1/(2:ℝ)^(h+1) else 0 := by
  by_cases p : 2≤h
  · simpa [p] using level p l
  rw [if_neg (by omega : ¬(2≤h ∧ r=h-1)),add_zero,shifted l,show r=0 by omega]
  rfl

theorem allTotal (h : ℕ) :
    (∑ r ∈ range h, energy (indicator (Hits 5)) h r) =
      (color h).card/(2:ℝ)^h*(1-(color h).card/(2:ℝ)^h) +
      if 2≤h then 1/(2:ℝ)^(h+1) else 0 := by
  by_cases p : 2≤h
  · rw [if_pos p,variance p]
  rw [if_neg p,add_zero,←FloorBits.total (show color h ⊆ Q3ShellCount.box h from filter_subset ..)]
  apply sum_congr rfl
  intro r hr
  simpa [p] using every (mem_range.mp hr)

#print axioms every
#print axioms allTotal
#print axioms transport
#print axioms level
#print axioms total
#print axioms variance
#print axioms persistent
end
end FloorShadowDefect
