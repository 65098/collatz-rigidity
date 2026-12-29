import ShellRow
import FloorCanonical

/-! Small deleted positions have actual odd entrance witnesses. Thus
a lower bound on all entrance sources removes the deletion entirely. -/
namespace ShellEntryHeight
open Finset CrossScale Q1Retention RecordShare ShellInput UnitEntry

variable {x L b i j : ℕ} {I : Finset ℕ}

theorem placed (a : ShellSlope.candidate L x b) :
    ∃ j, enters x b (place x b) j := by
  classical
  obtain ⟨_,n,u,_,e⟩ := a
  have w : ∃ r, ∃ i, S^[r] b = S^[i] x := ⟨n,u,e⟩
  obtain ⟨k,q⟩ := Nat.find_spec w
  have p : enters x b k (Nat.find w) :=
    ⟨q,fun r hr l f => Nat.find_min w hr ⟨l,f⟩⟩
  exact Classical.epsilon_spec (show ∃ i j, enters x b i j from ⟨_,_,p⟩)

theorem source (m : i ∈ bad x L) :
    ∃ b < 2^L, b%2=1 ∧ ∃ j, enters x b i j := by
  classical
  obtain ⟨b,u,rfl⟩ := mem_image.mp m
  obtain ⟨l,a⟩ := mem_filter.mp (show b ∈ small x L from u)
  exact ⟨b,mem_range.mp l,a.1,placed a⟩

theorem budget (l : 64≤L) (o : x%2=1) (g : Function.Injective (run x))
    (a : ∀ i ∈ I, ∀ b, b%2=1 → ∀ j, enters x b i j → 2^L≤b)
    (d : ℕ → ℕ) :
    (∑ i ∈ I, f x i (d i)) ≤ cost L := by
  refine ShellRow.budget l o g ?_ d
  intro i hi p
  obtain ⟨b,t,q,j,w⟩ := source p
  exact t.not_ge (a i hi b q j w)

theorem meet (o : x%2=1) (p : b%2=1) (a : enters x b i j) :
    FloorMeet.meet x b := by
  obtain ⟨u,_,e⟩ := reach x (by omega) i
  obtain ⟨v,_,d⟩ := reach b (by omega) j
  exact ⟨u,v,e.trans (a.1.symm.trans d.symm)⟩

theorem classBudget (l : 64≤L) (o : x%2=1) (g : Function.Injective (run x))
    (a : 2^L ≤ FloorCanonical.least x) (I : Finset ℕ) (d : ℕ → ℕ) :
    (∑ i ∈ I, f x i (d i)) ≤ cost L := by
  apply budget l o g _ d
  intro i _ b p j e
  exact a.trans ((FloorCanonical.spec (by omega : 0<x)).2.2 b (by omega) (meet o p e))

theorem classSeries (l : 64≤L) (o : x%2=1) (g : Function.Injective (run x))
    (a : 2^L ≤ FloorCanonical.least x) (d : ℕ → ℕ) :
    Summable (fun i => f x i (d i)) ∧ (∑' i, f x i (d i)) ≤ cost L := by
  have v (i : ℕ) := UnitEntry.pos o i (d i)
  have w (I : Finset ℕ) := classBudget l o g a I d
  exact ⟨summable_of_sum_le v w,Real.tsum_le_of_sum_le v w⟩

#print axioms classSeries
#print axioms placed
#print axioms source
#print axioms budget
#print axioms classBudget
end ShellEntryHeight
