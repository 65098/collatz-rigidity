-- Lean 4.30.0-rc2. A single slot dominates all normalized variation tests.
import IslandPortRatioFineResult
import ForestJointGap
namespace IslandPortRatioPeak
open GuardLinkWordTight GuardLinkWordBand GuardLinkPoolPhase ForestGateFamily ForestPoolPairs
open GuardDualTable IslandPortRatioPoolWord IslandPortRatioPoolMatch IslandPortRatioPalette
open IslandPortRatioRelay StripTriStamp Finset Classical
noncomputable section
variable {n d : ℕ} {P Q : Pair n}
abbrev Index (n : ℕ) := (Col n) × Bool
def A (P : Pair n) (s : Index n) := a P s.1 s.2
def M (P : Pair n) (s : Index n) := m P s.1 s.2
def dominates (P : Pair n) (s : Index n) :=
  ∀ t : Index n, A P t*M P s≤A P s*M P t

theorem positive (P : Pair n) (s : Index n) : 0<A P s := by unfold A a mult;split <;> positivity
theorem existsBest (P : Pair n) : ∃ s, dominates P s := by
  have aux (V : Finset (Index n)) (e : V.Nonempty) :
      ∃ s∈V,∀ t∈V,A P t*M P s≤A P s*M P t := by
    induction V using Finset.induction_on with
    | empty => simp at e
    | @insert i V u ih =>
      by_cases g : V.Nonempty
      · obtain ⟨s,t,h⟩ := ih g
        rcases le_total (A P i*M P s) (A P s*M P i) with k|k
        · exact ⟨s,mem_insert_of_mem t,fun j m => (mem_insert.mp m).elim (fun w => w.symm ▸ k) (h j)⟩
        refine ⟨i,mem_insert_self ..,?_⟩
        intro j b
        rcases mem_insert.mp b with rfl|w
        · exact le_rfl
        apply Nat.le_of_mul_le_mul_left _ (show 0<M P s from pos P _ _)
        linarith only [Nat.mul_le_mul_right (M P i) (h j w),Nat.mul_le_mul_right (M P j) k]
      simp [not_nonempty_iff_eq_empty.mp g]
  obtain ⟨s,_,p⟩ := aux univ ⟨(0,false),mem_univ _⟩
  exact ⟨s,fun t => p t (mem_univ _)⟩

theorem scales (h : 2^128≤n) (p : real P) (s : Index n) :
    (2:ℤ)^height n*M P s≤8*(A P s*2^((row P).h s.1):ℤ) ∧
    (A P s:ℤ)*2^((row P).h s.1)≤M P s*(2:ℤ)^height n := by
  have g := p.1.2.2.2.2.2.2.1 P.v p.2.2
  exact scale h (show Valid (rowPort P) (rowPort P).i from ⟨g.1.1.1.1,g.2.1,g.2.1⟩)
    (show Link (rowPort P) (rowPort P) ((row P).h s.1) from ⟨s.1,s.1,s.2,s.2,rfl,rfl,rfl⟩)

theorem nearMin (h : 2^128≤n) (p : real P) {s} (u : dominates P s) (t : Index n) :
    (row P).h s.1≤(row P).h t.1+3 := by
  have r : (A P t:ℤ)*M P s≤A P s*(M P t:ℤ) := by exact_mod_cast u t
  have d : (0:ℤ)<A P t := by exact_mod_cast positive P t
  have f : (0:ℤ)<M P s := by exact_mod_cast (show 0<M P s from pos P _ _)
  have q : (2:ℤ)^((row P).h s.1)≤2^((row P).h t.1+3) := by
    apply le_of_mul_le_mul_left _ (mul_pos d f)
    rw [pow_add]
    linarith only [mul_le_mul_of_nonneg_right r (show (0:ℤ)≤2^((row P).h s.1) by positivity),
      mul_le_mul_of_nonneg_right (scales h p s).2 (show (0:ℤ)≤M P t by exact_mod_cast (pos P t.1 t.2).le),
      mul_le_mul_of_nonneg_right (scales h p t).1 f.le]
  exact (pow_le_pow_iff_right₀ (by decide : (1:ℤ)<2)).mp q

def pass (P : Pair n) (d : ℕ) (v : ℤ) (s : Index n) :=
  (2:ℤ)^d*|(A P s:ℤ)*v|<M P s
theorem exactTest {s} (u : dominates P s) (d : ℕ) (v : ℤ) :
    (∀ j,pass P d v j) ↔ pass P d v s := by
  refine ⟨fun h => h s,?_⟩
  intro h j
  have m : (0:ℤ)<M P s := by exact_mod_cast (show 0<M P s from pos P _ _)
  have b : (0:ℤ)<M P j := by exact_mod_cast (show 0<M P j from pos P _ _)
  have r : (A P j:ℤ)*M P s≤A P s*(M P j:ℤ) := by exact_mod_cast u j
  unfold pass at *
  rw [abs_mul,abs_of_nonneg (by positivity : (0:ℤ)≤A P s)] at h
  rw [abs_mul,abs_of_nonneg (by positivity : (0:ℤ)≤A P j)]
  apply lt_of_mul_lt_mul_left _ m.le
  linarith only [mul_lt_mul_of_pos_left h b,mul_le_mul_of_nonneg_right r (show (0:ℤ)≤2^d*|v| by positivity)]
#print axioms nearMin
#print axioms exactTest
end
end IslandPortRatioPeak
