import OddVisitBudget
namespace OddVisitCenter
open OddVisitBudget CentralSupport WordClasses FoldShell Finset Classical Clock24
open PortResidualBand
noncomputable section
variable {d c : ℕ}

def paid (F : Finset ℕ) (H c d : ℕ) (k : Key) :=
  if cost d k.2 ≤ 2*c*d ∧ k.2 ∉ F then miss H k.1 else 0

theorem split (F : Finset ℕ) (H c d : ℕ) :
    CentralSupport.count d (2^d) (center c d) ≤
      CentralSupport.count d (2^d) (paid F H c d) + scale (mark F) d := by
  unfold CentralSupport.count scale
  rw [←TripleAverage.add]
  apply HubVariance.mono
  intro i _
  have e : odds (2^d+i) d = odds i d := by
    rw [add_comm]
    simpa using (DeepFork.shadow i 1 d).1
  simp only [key,center,paid,mark,e]
  by_cases g : odds i d ∈ F
  · simp [g];split <;> simp [live]; split <;> omega
  by_cases h : cost d (odds i d) ≤ 2*c*d
  · simpa [g,h] using FoldShell.dom H (CrossScale.run (2^d+i) d)
  simp [g,h]

def window (F : Finset ℕ) (H c d : ℕ) :=
  weight d (2^d) (paid F H c d)

theorem expand (F : Finset ℕ) (H c d : ℕ) :
    window F H c d = ∑ s ∈ range (d+1),
      if cost d s ≤ 2*c*d ∧ s ∉ F then (layer d H s).card*3^(d-s) else 0 := by
  unfold window CentralSupport.weight paid
  convert PortResidualBand.expand d H (fun s => cost d s ≤ 2*c*d ∧ s ∉ F) using 1 <;> congr 2 <;> funext k <;> split <;> simp_all

def K (c : ℕ) := (51*(4*c))^3

theorem point (F : Finset ℕ) (H : ℕ) (p : 0<d)
    (h : 2^d ≤ c * FoldShell.sum live (2^d) (2^d)) :
    (1:ℝ) ≤ 4*c * mass (mark F) d + K c * ((window F H c d:ℝ)/3^d) := by
  by_cases q : 2^d ≤ 4*c * scale (mark F) d
  · apply le_add_of_le_of_nonneg _ (by positivity)
    unfold OddVisitBudget.mass
    rw [←mul_div_assoc,le_div_iff₀ (by positivity),one_mul]
    exact_mod_cast q
  have a := (concentration c d (2^d) p h).trans (Nat.mul_le_mul_left _ (split F H c d))
  rw [mul_add] at a
  have j : 2^d ≤ 4*c * CentralSupport.count d (2^d) (paid F H c d) := by
    linarith only [a,lt_of_not_ge q]
  have u := CentralSupport.uniform d (2^d) (51*(4*c)) (paid F H c d) (by
    intro k
    unfold paid miss
    split_ifs <;> omega)
  have r := Nat.mul_le_mul_left (51*3^d) j
  rw [←mul_assoc,mul_right_comm 51 (3^d) (4*c)] at r
  have t := Nat.le_of_mul_le_mul_right (r.trans u) (Nat.two_pow_pos d)
  have z : 3^d ≤ K c * window F H c d := by unfold K window;omega
  apply le_add_of_nonneg_of_le (by unfold OddVisitBudget.mass;positivity)
  rw [←mul_div_assoc,le_div_iff₀ (by positivity),one_mul]
  exact_mod_cast z

#print axioms point
end
end OddVisitCenter
