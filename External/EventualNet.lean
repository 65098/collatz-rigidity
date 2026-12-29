import EventualMix

/-! Finite-defect extension of NetCut. Subtract the signed mass crossing
the colour boundary, including edges with both endpoints in the low region. -/
namespace EventualNet
open scoped Classical
open Finset CrossScale NetAverage NetCharge NetSum StreamPush StreamEdge Filter Topology
noncomputable section
variable {P : ℕ → Prop}

def change (P : ℕ → Prop) (x : ℕ) : ℝ :=
  (if P (T x) then mass x else 0) - (if P x then mass x else 0)

def corrected (P : ℕ → Prop) := net P - ∑' x, change P x

theorem finite {N : ℕ} (h : ∀ x ≥ N, P (T x) ↔ P x) :
    ∑' x, change P x = ∑ x ∈ range N, change P x := by
  apply tsum_eq_sum
  intro x hx
  simp [change,h x (not_lt.mp (mt mem_range.mpr hx))]

theorem flow (h : ∀ᶠ x in atTop, P (T x) ↔ P x) :
    ∀ᶠ n : ℕ in atTop, (∑ y ∈ range (3*n), part P y) - (∑' x, change P x) =
      amount (side P 0 (3*n) (6*n)) - amount (side P 1 (2*n) (3*n)) := by
  obtain ⟨N,p⟩ := eventually_atTop.mp h
  filter_upwards [eventually_ge_atTop N] with n hn
  let B := (range (3*n)).filter P
  let A := (range (6*n)).filter fun x => T x < 3*n ∧ P x
  have r : pre B = (range (6*n)).filter fun x => T x < 3*n ∧ P (T x) := by
    ext x
    simp only [inverse,B,mem_filter,mem_range]
    exact ⟨fun v => ⟨by unfold T at v; split at v <;> omega,v⟩,And.right⟩
  have c : (∑' x, change P x) = amount (pre B) - amount A := by
    rw [finite (N:=6*n) (fun x hx => p x (by omega)),r]
    unfold A amount
    rw [sum_filter,sum_filter,←sum_sub_distrib]
    apply sum_congr rfl
    intro x _
    by_cases w : T x < 3*n
    · simp [change,w]
    have u : N ≤ x := by unfold T at w; split at w <;> omega
    simp [change,w,p x u]
  have e : A ∪ side P 1 (2*n) (3*n) = B ∪ side P 0 (3*n) (6*n) := by
    ext x
    simp only [mem_union,A,B,side,mem_filter,mem_Ico,mem_range]
    by_cases q : P x <;> simp only [q,T] <;> split <;> grind
  have d : Disjoint A (side P 1 (2*n) (3*n)) := by
    apply disjoint_left.mpr
    intro x a b
    have u := (mem_filter.mp a).2.1
    obtain ⟨v,_,j⟩ := mem_filter.mp b
    have := (mem_Ico.mp v).1
    unfold T at u;split at u <;> omega
  have s : Disjoint B (side P 0 (3*n) (6*n)) := by
    apply disjoint_left.mpr
    intro x a b
    exact (mem_range.mp (mem_filter.mp a).1).not_ge (mem_Ico.mp (mem_filter.mp b).1).1
  unfold part
  rw [←sum_filter,account,c]
  have q := congrArg amount e
  unfold amount at *
  rw [sum_union d,sum_union s] at q
  unfold B at *
  linarith only [q]

theorem limit (h : ∀ᶠ x in atTop, P (T x) ↔ P x) :
    Tendsto (fun n : ℕ => H P (3*n) (6*n)/2 - H P (2*n) (3*n)/2) atTop (𝓝 (corrected P)) := by
  have m : Tendsto (fun n : ℕ => 3*n) atTop atTop := tendsto_atTop_mono (fun n => by simp only [id];omega) tendsto_id
  have f := (paid P).hasSum.tendsto_sum_nat.comp m
  change Tendsto (fun n : ℕ => ∑ y ∈ range (3*n), part P y) atTop (𝓝 (net P)) at f
  have a := EventualMix.half (a:=3) (b:=6) (p:=0) h (by decide) (by decide) (by decide) (by decide)
  have b := EventualMix.half (a:=2) (b:=3) (p:=1) h (by decide) (by decide) (by decide) (by decide)
  have z := ((f.sub (tendsto_const_nhds (x := ∑' x, change P x))).sub a).add b
  rw [sub_zero,add_zero] at z
  apply z.congr'
  filter_upwards [flow h] with n q
  rw [q];ring

theorem twice (h : ∀ᶠ x in atTop, P (T x) ↔ P x) :
    ∀ᶠ n : ℕ in atTop, ∑ x ∈ side P 0 (4*n) (6*n), (1:ℝ)/x = H P (2*n) (3*n)/2 := by
  obtain ⟨N,w⟩ := eventually_atTop.mp h
  filter_upwards [eventually_ge_atTop N] with n hn
  have v (x : ℕ) (a : 2*n ≤ x) : P (2*x) ↔ P x := by simpa [T] using (w (2*x) (by omega)).symm
  have e : side P 0 (4*n) (6*n) = ((Ico (2*n) (3*n)).filter P).image (fun x => 2*x) := by
    ext x
    simp only [side,mem_filter,mem_Ico,mem_image]
    constructor
    · rintro ⟨a,b,c⟩
      have u : 2*(x/2)=x := by omega
      exact ⟨x/2,⟨by omega,(v _ (by omega)).mp (by rw [u];exact b)⟩,u⟩
    rintro ⟨y,⟨a,b⟩,rfl⟩
    exact ⟨by omega,(v y (by omega)).mpr b,by omega⟩
  rw [e,sum_image (by intro x _ y _ u;dsimp at u;omega),sum_filter,H,sum_div]
  apply sum_congr rfl
  intro x _
  by_cases a : P x <;> simp [NetShift.g,a]; ring

theorem harmonic (h : ∀ᶠ x in atTop, P (T x) ↔ P x) :
    Tendsto (fun n : ℕ => H P (3*n) (4*n)) atTop (𝓝 (2*corrected P)) := by
  have v := NetPeriod.parity (r:=1) (p:=0) (f:=fun _ => 1) (by decide) (by decide)
    (fun _ => rfl) (by simp [NetPeriod.W])
  have z := ((limit h).add (EventualMix.average (a:=4) (b:=6) h v (by decide) (by decide) (by decide))).const_mul 2
  rw [add_zero] at z
  apply z.congr'
  filter_upwards [twice h] with n q
  rw [q]
  have e : H P (3*n) (4*n) + H P (4*n) (6*n) = H P (3*n) (6*n) :=
    sum_Ico_consecutive _ (by omega) (by omega)
  linarith only [e]

#print axioms finite
#print axioms flow
#print axioms harmonic
end
end EventualNet
