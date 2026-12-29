-- Lean 4.30.0-rc2. The same fixed lag survives on a non-small subset of levels.
import GuardMassReduce
namespace GuardMassDigit
open GuardMassReduce GuardMissEnergy GuardBloomCost Finset Classical
noncomputable section
variable (P : Family)
theorem choose {ι : Type} (T : Finset ι) (F : ι → Family)
    (p : ¬ Small P) (v : ∀ j,P j ⊆ T.biUnion (fun a => F a j)) :
    ∃ a∈T, ¬Small (F a) := by
  by_contra! h
  exact p (mono v (GuardMassReduce.union F T h))
def part (W a j : ℕ) := (P j).filter (fun _ => j%W=a)
theorem lag (s : ∀ j,P j ⊆ DepthPool.pool j) (p : ¬Small P) (W : ℕ) :
    ∃ d>W, ¬Small (pair P d) := by
  obtain ⟨a,_,u⟩ := choose P (range (W+1)) (part P (W+1)) p
    (fun j y m => mem_biUnion.mpr ⟨_,mem_range.mpr (Nat.mod_lt j (Nat.succ_pos W)),
      mem_filter.mpr ⟨m,rfl⟩⟩)
  have b := mt (reduce _ (fun j => (show part P (W+1) a j ⊆ P j from filter_subset _ _).trans (s j))).mpr u
  push Not at b
  obtain ⟨d,l,h⟩ := b
  by_cases v : W<d
  · refine ⟨d,v,fun z => h (mono ?_ z)⟩
    intro j y m
    obtain ⟨g,t,e⟩ := mem_filter.mp m
    exact mem_filter.mpr ⟨(mem_filter.mp g).1,t,(mem_filter.mp e).1⟩
  exfalso
  apply h
  have e : ∀ j, pair (part P (W+1) a) d j=∅ := by
    intro j
    apply eq_empty_iff_forall_notMem.mpr
    intro y m
    obtain ⟨g,t,f⟩ := mem_filter.mp m
    have r := (mem_filter.mp f).2.trans (mem_filter.mp g).2.symm
    have z : W+1 ∣ d := by
      have z := (Nat.modEq_iff_dvd' (Nat.sub_le j d)).mp r
      rwa [Nat.sub_sub_self t] at z
    exact v (Nat.le_of_dvd l z)
  intro ε t
  exact ⟨0,le_rfl,fun q T _ => by simp [GuardSourceTower.mass,e];positivity⟩

def word (d b j : ℕ) := (P j).filter (fun y => y/2^(j-d+1)=b)
theorem digit (s : ∀ j,P j ⊆ DepthPool.pool j) (p : ¬Small P)
    {d : ℕ} (u : ∀ j, ∀ y∈P j, d≤j) :
    ∃ b<2^d, ¬Small (word P d b) := by
  obtain ⟨b,v,t⟩ := choose P (range (2^d)) (word P d) p (by
    intro j y m
    apply mem_biUnion.mpr
    refine ⟨_,mem_range.mpr ?_,mem_filter.mpr ⟨m,rfl⟩⟩
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _),← pow_add,show d+(j-d+1)=j+1 by have := u j y m;omega]
    exact mem_range.mp (fitsPool _ (s _ m)))
  exact ⟨b,mem_range.mp v,t⟩
#print axioms lag
#print axioms digit
end
end GuardMassDigit
