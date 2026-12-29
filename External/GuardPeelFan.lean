-- Lean 4.30.0-rc2. Interface for the joint population, quadratic spacing and fan test.
import GuardPeelRank
import ForestFork
import GuardTwinFar
namespace GuardPeelFan
open GuardPeelHeight GuardMissEnergy GuardMissPair GuardMissPeel GuardPeelSpread
open GuardBloomCost StripPostClock StripMeetFan IslandPortMenuFee ForestMenuResidual
open Finset Classical CrossScale Clock24
noncomputable section
variable (K : ℕ → ℕ → ℕ → ℕ) (A : ℕ → ℕ)
variable (C : ℕ → ℕ → ℕ → Finset ℕ) (Z : ℕ → ℕ → ℕ → ℕ → StripAnchor.Table)
local notation "Q" => ForestCombined.P K A C Z

theorem regular : good Q := by
  refine ⟨ForestCombined.clean K A C Z,fun i x h => ?_⟩
  have p := ForestMenuEnergy.twin K A C Z i (ForestCombined.sub K A C Z i h)
  exact ForestFirst.reg (GuardTwinFar.sub K i p)

theorem test {U : Family} (s : ∀ j, U j ⊆ Q j) {V : Selection} {i x j y d t : ℕ}
    (m : y∈kids U V i x j) (z : i+1<2^(bits (j-i)))
    (l : d<limit (j-i)) (q : t<limit (j-i))
    (e : run y (j+1+(j-i)+d)=run x t) :
    let a := run y (j+1+(j-i))
    let F := fan (ForestCombined.source K A C Z) (i+1) (j-i) x x (d,t,odds a d)
    a∈F ∧ radius (j-i)≤F.card ∧ 120*StripPostClock.unit (j-i)≤17*d+95 := by
  obtain ⟨p,b⟩ := mem_filter.mp m
  obtain ⟨u,r⟩ := mem_filter.mp p
  obtain ⟨h,g,_⟩ := mem_filter.mp (mem_sdiff.mp b).1
  have a := mem_range.mp h
  have f := mem_range.mp (fitsPool _ ((ForestCombined.clean K A C Z) _ _ (s j u)).1)
  have k := IslandPortWeightCore.sub _ j (s j u)
  have w := StripFanCore.inside (ForestCombined.base K A C Z) (j-i) f k
    (k:=i) (u:=j) g.1 g.2 (by omega) le_rfl z
    (by rwa [Nat.mod_eq_of_lt f]) l q (by rwa [Nat.mod_eq_of_lt f,r])
  rw [Nat.mod_eq_of_lt f,show j+1-(j-i)=i+1 by omega,r] at w
  exact ⟨w.1,w.2,StripFanJoint.spread w.2 (fun _ o => (mem_filter.mp o).2.1)⟩

variable (D : ActiveWalk.Budget)
theorem fork {U : Family} (s : ∀ j, U j ⊆ Q j) {H V R n i x} {W q m : ℕ}
    (p : x∈stage U H V R (n+1) i) (w : 0<W)
    (a : 97*(m:ℝ)≤R n) (b : GuardPeelRank.rate D q ≤ R n) (h : W*(m+1)≤q^2) :
    ForestFork.Fork (stage U H V R n) H (V n) m W i x := by
  have r := regular K A C Z
  have u : good U := ⟨fun j y z => r.1 j y (s j z),fun j y z => r.2 j y (s j z)⟩
  obtain ⟨T,o,t,d⟩ := GuardPeelPack.parents (P:=U)
    (fun j y z => ForestCombined.large K A C Z j y (s j z)) p
  obtain ⟨L,v,l,g,e⟩ := GuardPeelRank.pack D U i x u p w b h
  have f : (m:ℝ)≤T.card := by linarith
  exact ⟨⟨T,o,by exact_mod_cast f,t⟩,L,v,l.le,fun j z => by have := g j z;omega,
    e,fun j z => (mem_filter.mp (v z)).2⟩
#print axioms regular
#print axioms test
#print axioms fork
end
end GuardPeelFan
