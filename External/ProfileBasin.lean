import ProfileClass
import FloorAtoms
import PeriodSpine

/-! A finite odd basin with a simultaneous time and height cutoff. -/
namespace ProfileBasin
open Finset ProfileCharge Q1Retention Filter Topology
variable {x N M : ℕ}

def C (N : ℕ) : Finset ℕ := (range (N+1)).filter fun x =>
  x%2=1 ∧ (List.range (N+1)).any (fun j => decide (S^[j] x=1) &&
    (List.range (j+1)).all (fun i => decide (S^[i] x ≤ N))) = true

theorem mem : x ∈ C N ↔ x%2=1 ∧ ∃ j ≤ N, S^[j] x=1 ∧ ∀ i ≤ j, S^[i] x ≤ N := by
  simp only [C,mem_filter,mem_range,List.any_eq_true,List.all_eq_true,List.mem_range,
    Bool.and_eq_true,decide_eq_true_eq,Nat.lt_succ_iff]
  exact ⟨And.right,fun h => ⟨by obtain ⟨_,j,_,_,w⟩ := h; exact w 0 (Nat.zero_le _),h⟩⟩

theorem mono : Monotone C := by
  intro n m h x u
  obtain ⟨a,j,l,t,g⟩ := mem.mp u
  exact mem.mpr ⟨a,j,l.trans h,t,fun i v => (g i v).trans h⟩

theorem closed (a : x ∈ C N) : S x ∈ C N := by
  obtain ⟨o,j,l,t,g⟩ := mem.mp a
  cases j with
  | zero =>
    change x=1 at t
    subst x
    have e : S 1 = 1 := by
      change oddPart (2*1) = 1
      rw [ev,od 1 (by decide)]
    rwa [e]
  | succ j =>
    refine mem.mpr ⟨PeriodSpine.oddIter (by omega) o 1,j,by omega,t,?_⟩
    intro i hi
    exact g (i+1) (by omega)

theorem exhaust : (∃ N, x ∈ C N) ↔ x%2=1 ∧ GateTest.Converges x := by
  constructor
  · rintro ⟨n,u⟩
    obtain ⟨o,j,_,g,_⟩ := mem.mp u
    obtain ⟨d,_,t⟩ := Q1Retention.reach x (by omega) j
    exact ⟨o,d,t.trans g⟩
  rintro ⟨o,i,e⟩
  let j := Clock24.odds x i
  have u := Q3ShellOdd.project x i
  rw [show CrossScale.run x i=1 from e,od 1 (by decide),od x o] at u
  let f := fun k => S^[k] x
  exact ⟨max j ((range (j+1)).sup f),mem.mpr
    ⟨o,j,le_max_left ..,u.symm,fun k h =>
      (le_sup (f:=f) (mem_range.mpr (Nat.lt_succ_of_le h))).trans (le_max_right ..)⟩⟩

noncomputable section
open ProfileClass
def flux (N : ℕ) := ∑ x ∈ C N, beta x

theorem limit : Tendsto flux atTop (𝓝 (κ * FloorLaw.mass 1)) := by
  let f := fun N x => if x ∈ C N then beta x else 0
  let g := fun x => if FloorCanonical.least x=1 then beta x else 0
  let A : Set ℕ := {x | x%2=1}
  have t : HasSum (A.indicator g) (κ * FloorLaw.mass 1) :=
    (hasSum_subtype_iff_indicator (s:=A) (f:=g)).mp (classSum 1)
  have p (x : ℕ) : Tendsto (fun N => f N x) atTop (𝓝 (A.indicator g x)) := by
    apply tendsto_const_nhds.congr'
    by_cases v : ∃ N, x ∈ C N
    · obtain ⟨o,c⟩ := exhaust.mp v
      have d := (FloorLaw.reaches (by omega : 0<x)).mpr c
      obtain ⟨n,u⟩ := v
      filter_upwards [eventually_ge_atTop n] with N h
      simp [A,Set.indicator,g,f,o,d,mono h u]
    filter_upwards with N
    have z : x ∉ C N := fun h => v ⟨N,h⟩
    by_cases o : x%2=1
    · have d : FloorCanonical.least x ≠ 1 := fun h =>
        v (exhaust.mpr ⟨o,(FloorLaw.reaches (by omega)).mp h⟩)
      simp [A,Set.indicator,g,f,o,d,z]
    simp [A,Set.indicator,f,o,z]
  have b : ∀ᶠ N in atTop, ∀ x, ‖f N x‖ ≤ |if x%2=1 then beta x else 0| := by
    filter_upwards with N x
    by_cases u : x ∈ C N
    · simp [f,u,(mem.mp u).1]
    simp [f,u]
  rw [←t.tsum_eq]
  apply (tendsto_tsum_of_dominated_convergence oddPaid.abs p b).congr'
  filter_upwards with N
  rw [tsum_eq_sum (s:=C N) (fun x h => if_neg h)]
  exact sum_congr rfl (fun x h => if_pos h)

theorem criterion : Tendsto flux atTop (𝓝 κ) ↔ ∀ x, 0<x → GateTest.Converges x := by
  rw [←FloorLaw.criterion]
  constructor
  · intro t
    exact mul_left_cancel₀ ProfileClass.positive.ne'
      ((tendsto_nhds_unique limit t).trans (mul_one κ).symm)
  intro h
  simpa only [h,mul_one] using limit

def external (N x : ℕ) : ℝ :=
  if x%2=1 ∧ x ∉ C N ∧ S x ∈ C N then StreamEdge.mass x else 0

theorem boundary (N : ℕ) : HasSum (external N) (flux N) := by
  have t := hasSum_sum (s:=C N) (f:=input) (a:=fun y => beta y + StreamEdge.mass y)
    (fun y h => incoming (mem.mp h).1)
  let d := fun x => if x ∈ C N then StreamEdge.mass x else 0
  have u : HasSum d (∑ x ∈ C N, StreamEdge.mass x) := by
    convert hasSum_sum_of_ne_finset_zero (s:=C N) (f:=d) (fun _ h => if_neg h) using 1
    · exact sum_congr rfl (fun _ h => (if_pos h).symm)
    · infer_instance
  have v := t.sub u
  rw [sum_add_distrib,add_sub_cancel_right] at v
  have e : (fun x => (∑ y ∈ C N, input y x) - d x) = external N := by
    funext x
    by_cases o : x%2=1
    · by_cases h : x ∈ C N
      · simp [input,o,external,d,h,closed h]
      simp [input,o,external,d,h]
    have h : x ∉ C N := fun a => o (mem.mp a).1
    simp [input,o,external,d,h]
  rw [e] at v
  exact v

#print axioms exhaust
#print axioms limit
#print axioms criterion
#print axioms boundary
end
end ProfileBasin
