-- Lean 4.30.0-rc2, compiled against the local density bridge.
import Support
import Proofs.ReachSupport
namespace PortResidualBand
open Finset Classical WordClasses CrossScale Clock24 FoldShell HeightGain
open CentralSupport CoverProgress TernaryBand
noncomputable section
variable {d s H y c : ℕ}

def reached (d : ℕ) := (keys d (2^d) (2^d)).toFinset
def layer (d H s : ℕ) := ((reached d).filter fun k => k.2=s ∧ ¬Safe H k.1).image Prod.fst
theorem atLayer : y∈layer d H s ↔ (y,s)∈keys d (2^d) (2^d) ∧ ¬Safe H y := by
  simp [layer,reached,Prod.exists]
theorem witness (h : y∈layer d H s) : ∃ x,Shell d x ∧ run x d=y ∧ odds x d=s := by
  obtain ⟨i,I,e⟩ := (present ..).mp (atLayer.mp h).1
  exact ⟨_,by unfold Shell;exact ⟨Nat.le_add_right (2^d) i,by omega⟩,
    congrArg Prod.fst e,congrArg Prod.snd e⟩
theorem limits (h : y∈layer d H s) :
    s≤d ∧ Band s y ∧ 2^s*(y-2*3^s)≤3^s := by
  obtain ⟨x,X,rfl,rfl⟩ := witness h
  refine ⟨Competition.oddsBound ..,band X,?_⟩
  simpa using (TernaryBand.window x d 1 2 1 (by decide) (by simpa using X.1)
    (by simpa using X.2)).2
theorem total_eq (l : List Key) (f : Key → ℕ) (a : l.Nodup) :
    total l f=∑ k∈l.toFinset,f k := by
  induction l with
  | nil => simp [total]
  | cons k t ih =>
    obtain ⟨m,r⟩ := List.nodup_cons.mp a
    rw [total,List.toFinset_cons,sum_insert (by simpa using m),ih r]
theorem expand (d H : ℕ) (P : ℕ → Prop) :
    total (keys d (2^d) (2^d)) (fun k => (if P k.2 then miss H k.1 else 0)*3^(d-k.2)) =
      ∑ s∈range (d+1),if P s then (layer d H s).card*3^(d-s) else 0 := by
  rw [total_eq _ _ (distinct ..)]
  let A := fun s => (reached d).filter fun k => k.2=s ∧ ¬Safe H k.1
  have eq (s : ℕ) : (layer d H s).card=(A s).card := by
    apply card_image_of_injOn
    intro k K l L e
    exact Prod.ext e ((mem_filter.mp K).2.1.trans (mem_filter.mp L).2.1.symm)
  have one (s : ℕ) : (if P s then (layer d H s).card*3^(d-s) else 0) =
      ∑ k∈reached d,if k.2=s then (if P k.2 then miss H k.1 else 0)*3^(d-k.2) else 0 := by
    rw [eq,←sum_filter]
    by_cases p : P s
    · rw [if_pos p,←smul_eq_mul,←sum_const]
      unfold A
      rw [←filter_filter,sum_filter]
      apply sum_congr rfl
      intro k K
      have e := (mem_filter.mp K).2
      by_cases a : Safe H k.1 <;> simp [e,p,miss,a]
    rw [if_neg p]
    symm;apply sum_eq_zero
    intro k K
    simp [(mem_filter.mp K).2,p]
  simp_rw [one]
  rw [sum_comm]
  apply sum_congr rfl
  intro k K
  have m : k.2∈range (d+1) := mem_range.mpr (Nat.lt_succ_of_le
    (CoverProgress.depth (List.mem_toFinset.mp K)))
  simp [m]
theorem raw (d : ℕ) : support (2^d) d (2^d) =
    ∑ s∈range (d+1),(layer d (2*2^d) s).card*3^(d-s) := by
  simpa [support] using expand d (2*2^d) (fun _ => True)
theorem center_eq (c d H : ℕ) : CentralSupport.window c d H =
    ∑ s∈range (d+1),if CentralSupport.cost d s≤2*c*d then (layer d H s).card*3^(d-s) else 0 :=
  by
    unfold CentralSupport.window CentralSupport.weight
    convert expand d H (fun s => CentralSupport.cost d s≤2*c*d) using 1 <;> congr 2 <;> funext x <;> split <;> simp_all
#print axioms raw
#print axioms center_eq
end
end PortResidualBand
