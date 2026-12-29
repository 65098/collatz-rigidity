import NetMix
namespace NetCut
open Finset Classical CrossScale NetAverage NetCharge NetSum StreamPush Filter Topology
noncomputable section
variable {P : ℕ → Prop}

theorem flow (h : ∀ x, P (T x) ↔ P x) (n : ℕ) :
    ∑ y ∈ range (3*n), part P y = amount (side P 0 (3*n) (6*n)) -
      amount (side P 1 (2*n) (3*n)) := by
  let B := (range (3*n)).filter P
  have e : pre B ∪ side P 1 (2*n) (3*n) = B ∪ side P 0 (3*n) (6*n) := by
    ext x
    simp only [mem_union,inverse,B,side,mem_filter,mem_Ico,mem_range,h]
    by_cases p : P x <;> simp only [p,T] <;> split <;> grind
  have d : Disjoint (pre B) (side P 1 (2*n) (3*n)) := by
    apply disjoint_left.mpr
    intro x a b
    have u := mem_range.mp (mem_filter.mp ((inverse x B).mp a)).1
    obtain ⟨v,_,j⟩ := mem_filter.mp b
    have := (mem_Ico.mp v).1
    unfold T at u;split at u <;> omega
  have c : Disjoint B (side P 0 (3*n) (6*n)) := by
    apply disjoint_left.mpr
    intro x a b
    exact (mem_range.mp (mem_filter.mp a).1).not_ge (mem_Ico.mp (mem_filter.mp b).1).1
  unfold part
  rw [←sum_filter,account]
  have q := congrArg amount e
  unfold amount at *
  rw [sum_union d,sum_union c] at q
  unfold B at *
  linarith only [q]

theorem limit (h : ∀ x, P (T x) ↔ P x) :
    Tendsto (fun n : ℕ => H P (3*n) (6*n)/2 - H P (2*n) (3*n)/2) atTop (𝓝 (net P)) := by
  have m : Tendsto (fun n : ℕ => 3*n) atTop atTop := tendsto_atTop_mono (fun n => by simp only [id];omega) tendsto_id
  have f := (paid P).hasSum.tendsto_sum_nat.comp m
  change Tendsto (fun n : ℕ => ∑ y ∈ range (3*n), part P y) atTop (𝓝 (net P)) at f
  have a := NetMix.half (a:=3) (b:=6) (p:=0) h (by decide) (by decide) (by decide) (by decide)
  have b := NetMix.half (a:=2) (b:=3) (p:=1) h (by decide) (by decide) (by decide) (by decide)
  have z := (f.sub a).add b
  rw [sub_zero,add_zero] at z
  apply z.congr'
  filter_upwards with n
  rw [flow h];ring

theorem twice (h : ∀ x, P (T x) ↔ P x) (n : ℕ) :
    ∑ x ∈ side P 0 (4*n) (6*n), (1:ℝ)/x = H P (2*n) (3*n)/2 := by
  have v (x : ℕ) : P (2*x) ↔ P x := by simpa [T] using (h (2*x)).symm
  have e : side P 0 (4*n) (6*n) = ((Ico (2*n) (3*n)).filter P).image (fun x => 2*x) := by
    ext x
    simp only [side,mem_filter,mem_Ico,mem_image]
    constructor
    · rintro ⟨a,b,c⟩
      have u : 2*(x/2)=x := by omega
      exact ⟨x/2,⟨by omega,(v _).mp (by rw [u];exact b)⟩,u⟩
    rintro ⟨y,⟨a,b⟩,rfl⟩
    exact ⟨by omega,(v y).mpr b,by omega⟩
  rw [e,sum_image (by intro x _ y _ u;dsimp at u;omega),sum_filter,H,sum_div]
  apply sum_congr rfl
  intro x _
  by_cases a : P x <;> simp [NetShift.g,a]; ring

theorem harmonic (h : ∀ x, P (T x) ↔ P x) :
    Tendsto (fun n : ℕ => H P (3*n) (4*n)) atTop (𝓝 (2*net P)) := by
  have v := NetPeriod.parity (r:=1) (p:=0) (f:=fun _ => 1) (by decide) (by decide)
    (fun _ => rfl) (by simp [NetPeriod.W])
  have z := ((limit h).add (average (a:=4) (b:=6) h v (by decide) (by decide) (by decide))).const_mul 2
  rw [add_zero] at z
  apply z.congr'
  filter_upwards with n
  rw [twice h]
  have e : H P (3*n) (4*n) + H P (4*n) (6*n) = H P (3*n) (6*n) :=
    sum_Ico_consecutive _ (by omega) (by omega)
  linarith only [e]
#print axioms harmonic
end
end NetCut
