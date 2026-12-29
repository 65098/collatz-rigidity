import EventualDensity
import ShellFloorPrefix
import ShellClassSeries

/-! True permanent minimum labels have natural densities. Bounds are
uniform over all finite subsets in a height shell. -/
namespace EventualMinimum
open Finset Filter Topology CrossScale Q3ShellCount FloorAtomTail EventualDensity PeriodPropagation
open scoped Classical
noncomputable section
variable {B : Finset ℕ} {b h : ℕ}

def mass (b : ℕ) := value fun x => minimum x=b

theorem stableSet (B : Finset ℕ) :
    ∀ᶠ x in atTop, minimum (T x) ∈ B ↔ minimum x ∈ B := by
  filter_upwards [eventually_gt_atTop (B.sup id)] with x p
  rw [step x]
  by_cases a : minimum (T x) ≤ x
  · rw [min_eq_right a]
  rw [min_eq_left (le_of_not_ge a)]
  exact iff_of_false (fun u => a ((le_sup (f:=id) u).trans p.le))
    (fun u => p.not_ge (le_sup (f:=id) u))

theorem atom (b : ℕ) : ∀ᶠ x in atTop, minimum (T x) = b ↔ minimum x = b := by
  simpa using stableSet {b}

theorem natural (b : ℕ) :
    Tendsto (ScaleCount.ratio fun x => minimum x=b) atTop (𝓝 (mass b)) :=
  density (atom b)

theorem point (b : ℕ) :
    Tendsto (FloorLaw.freq fun x => minimum x=b) atTop (𝓝 (mass b)) :=
  shell (atom b)

theorem positive (b : ℕ) : 0 ≤ mass b :=
  ge_of_tendsto (point b) (Eventually.of_forall (fun _ => by unfold FloorLaw.freq;positivity))

theorem finite (B : Finset ℕ) :
    ∑ b ∈ B, mass b = value (fun x => minimum x ∈ B) := by
  have e (h : ℕ) : (∑ b ∈ B, FloorLaw.freq (fun x => minimum x=b) h) =
      FloorLaw.freq (fun x => minimum x ∈ B) h := by
    unfold FloorLaw.freq
    rw [←sum_div]
    congr 1
    have t (P : ℕ → Prop) : (((box h).filter P).card:ℝ) =
        ∑ x ∈ box h, if P x then (1:ℝ) else 0 := by simp
    simp_rw [t]
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    split <;> rename_i z
    · rw [sum_eq_single_of_mem (minimum x) z]
      · simp
      intro b _ n
      exact if_neg (Ne.symm n)
    apply sum_eq_zero
    intro b hb
    exact if_neg (by rintro rfl; exact z hb)
  have t := tendsto_finset_sum B (f:=fun b h => FloorLaw.freq (fun x => minimum x=b) h)
    (fun b _ => point b)
  simp_rw [e] at t
  exact tendsto_nhds_unique t (shell (stableSet B))

theorem high (l : 64≤h) (s : ∀ b ∈ B, 2^h ≤ b) :
    saved * (∑ b ∈ B, mass b) ≤ 15*ShellInput.cost h := by
  rw [finite]
  exact total l (stableSet B) fun x _ m i => (s _ m).trans (min_le x i)

theorem floor (p : 0<mass b) : ∀ i, b ≤ run b i := by
  obtain ⟨h,t⟩ := ((point b).eventually (lt_mem_nhds p)).exists
  obtain ⟨x,_,e⟩ := FloorLaw.occupied t
  subst b
  exact permanent x

theorem size (s : B ⊆ box h) (q : ∀ b ∈ B, 0<mass b) :
    (B.card:ℝ) ≤ 2*ShellSharp.rate^h := by
  have t := ShellSharp.segment (h:=h) (A:=2) (E:=B)
    (fun z hz => ShellFloor.minimum (s hz) (floor (q z hz)) le_rfl)
    (2^h) (by rw [←mul_two,←pow_succ]; exact s)
  exact_mod_cast t

#print axioms natural
#print axioms high
#print axioms size
end
end EventualMinimum
