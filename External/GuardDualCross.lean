-- Lean 4.30.0-rc2. Uniform crossing of all common intermediate thresholds.
import GuardDualDistance
namespace GuardDualCross
open GuardDualTable GuardDualShift GuardDualLate GuardDualDistance GuardDualFuture
open GateTest Finset Classical Filter CrossScale FloorVisits ForestGateFamily
open ForestDualGate PrimitiveRoots IslandPortGateDest
noncomputable section
def Away (r x y : ℕ) := x+r<y ∨ y+r<x
def Clear (r x y : ℕ) := Away r x y ∧ Away r (2*x) y ∧ Away r x (2*y)
theorem scale {r x y N : ℕ} (h : Clear r x y) (u : N<2*x) (v : N<2*y)
    (a : x≤N) (b : y≤N) (i j : ℕ) :
    Away (2^(min i j)*r) (2^i*x) (2^j*y) := by
  have g {x y : ℕ} (h : Away r x y) (k : ℕ) :
      Away (2^k*r) (2^k*x) (2^k*y) := by
    unfold Away at *
    rw [← mul_add,← mul_add]
    exact h.imp (fun q => Nat.mul_lt_mul_of_pos_left q (Nat.two_pow_pos _))
      (fun q => Nat.mul_lt_mul_of_pos_left q (Nat.two_pow_pos _))
  rcases lt_trichotomy i j with c|c|c
  · have f := g h.2.2 i
    have d : 2^i*(2*y)≤2^j*y := by
      rw [← mul_assoc,← pow_succ]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) c)
    have t := Nat.mul_lt_mul_of_pos_left (a.trans_lt v) (Nat.two_pow_pos i)
    rw [min_eq_left c.le];unfold Away at *;omega
  · subst j;rw [min_self];exact g h.1 i
  have f := g h.2.1 j
  have d : 2^j*(2*x)≤2^i*x := by
    rw [← mul_assoc,← pow_succ]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) c)
  have t := Nat.mul_lt_mul_of_pos_left (b.trans_lt u) (Nat.two_pow_pos j)
  rw [min_eq_right c.le];unfold Away at *;omega
theorem path {i m : ℕ} (a : i≤m) (x : ℕ) : run (2^m*x) i=2^(m-i)*x := by
  rw [show 2^m*x=2^i*(2^(m-i)*x) by rw [← mul_assoc,← pow_add,Nat.add_sub_of_le a]]
  exact halve _ _
theorem hit {m x N B : ℕ} (a : x≤N) (b : N≤B) (_u : B<2^m*x) :
    ∃ t≤m, Landing B (2^m*x) (run (2^m*x) t) t := by
  have e : ∃ i,run (2^m*x) i≤B := ⟨m,by rw [halve];omega⟩
  exact ⟨Nat.find e,Nat.find_min' e (by rw [halve];omega),
    rfl,Nat.find_spec e,fun i l => lt_of_not_ge (Nat.find_min e l)⟩
def Crossing (N r x y : ℕ) := ∀ m B, N≤B → B<2^m*x → B<2^m*y →
    ∃ z v t u, Landing B (2^m*x) z t ∧ Landing B (2^m*y) v u ∧
      Converges z ∧ ¬Converges v ∧
      ∀ i≤t,∀ j≤u, Away (2^(min (m-i) (m-j))*r) (run (2^m*x) i) (run (2^m*y) j)
theorem cross {N r x y : ℕ} (h : Clear r x y) (u : N<2*x) (v : N<2*y)
    (a : x≤N) (b : y≤N) (l : Converges x) (q : ¬Converges y) : Crossing N r x y := by
  intro m B f g e
  obtain ⟨t,s,p⟩ := hit a f g
  obtain ⟨w,d,k⟩ := hit b f e
  have C (x m : ℕ) : Converges (2^m*x) ↔ Converges x := by
    simpa only [halve] using WordCover.reach (2^m*x) m
  refine ⟨_,_,t,w,p,k,(WordCover.reach _ _).mp ((C x m).mpr l),
    fun z => q ((C y m).mp ((WordCover.reach _ _).mpr z)),?_⟩
  intro i i0 j j0
  rw [path (i0.trans s),path (j0.trans d)]
  exact scale h u v a b _ _
#print axioms cross
end
end GuardDualCross
