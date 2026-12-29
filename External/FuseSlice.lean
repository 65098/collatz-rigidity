import FuseBlocks
namespace FuseSlice
open Finset Classical FuseFamily FuseShift FuseBlocks FuseTime GateTest
open FuseSieve FuseStatic ResidueImage ResidueBand
noncomputable section
variable {T R B q s n k D C M Q m : ℕ} {A : Tags} {J : Budget}

/-- A vertex with a convergent neighbour fraction of at least 1/q
    is expensive if its own trajectory does not converge. -/
theorem costOne {y : ℕ} (e : ¬Converges y) (p : ¬test A q y J) :
    A.card ≤ q*amount A y := by
  apply (le_of_not_gt p).trans
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro i I
  obtain ⟨t,l,g,_⟩ := mem_filter.mp I
  exact mem_filter.mpr ⟨t,fun b => e (b.mpr ⟨l,g⟩)⟩

theorem count {U : Finset ℕ} (u : Ready T) (p : 0 < B) (r : FuseWarm.K T+51 ≤ R)
    (a : FuseLocal.scale B R ≤ 3^s) (f : inBox A R) (v : A.Nonempty)
    (g : ∀ y ∈ U, y < 3^s ∧ ¬Converges y ∧ ¬test A q y J) :
    B*U.card ≤ 514*q*3^s := by
  have t := FuseLocal.budget (x:=0) u p r a f
  simp only [zero_add] at t
  have e : U.card*A.card ≤ q*(∑ y ∈ range (3^s), amount A y) := by
    rw [←smul_eq_mul,←sum_const,mul_sum]
    apply le_trans _ (sum_le_sum_of_subset (f:=fun y => q*amount A y)
      (show U ⊆ range (3^s) from fun y Y => mem_range.mpr (g y Y).1))
    exact sum_le_sum fun y Y => costOne (g y Y).2.1 (g y Y).2.2
  have z : B*(∑ y ∈ range (3^s), amount A y) ≤ 514*3^s*A.card := by exact_mod_cast t
  apply Nat.le_of_mul_le_mul_right _ (card_pos.mpr v)
  linarith only [Nat.mul_le_mul_left B e,Nat.mul_le_mul_left q z]

theorem line {U : Finset ℕ} (u : Ready T) (p : 0 < B) (r : FuseWarm.K T+51 ≤ R)
    (a : FuseLocal.scale B R ≤ 3^s) (f : inBox A R) (v : A.Nonempty)
    (g : ∀ y ∈ U, 3^s ≤ 2*y ∧ y < 3^s ∧ ¬Converges y) :
    (B:ℝ)*(∑ y ∈ U, 1/(y:ℝ)) ≤
      (B:ℝ)*(∑ y ∈ U.filter (fun y => test A q y J), 1/(y:ℝ))+1028*q := by
  let W := U.filter fun y => ¬test A q y J
  have sub (y) (Y : y ∈ W) := (mem_filter.mp Y).1
  have z : (B:ℝ)*W.card ≤ 514*q*3^s := by
    exact_mod_cast count (J:=J) (q:=q) u p r a f v
      (fun y Y => ⟨(g y (sub y Y)).2.1,(g y (sub y Y)).2.2,(mem_filter.mp Y).2⟩)
  have j (y) (Y : y ∈ W) : 1/(y:ℝ) ≤ 2/3^s := by
    have e := (g y (sub y Y)).1
    have h : 0 < 3^s := by positivity
    have b : 0 < y := by omega
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact_mod_cast e
  rw [←sum_filter_add_sum_filter_not U (fun y => test A q y J),mul_add]
  apply add_le_add le_rfl
  apply (mul_le_mul_of_nonneg_left (sum_le_sum j) (Nat.cast_nonneg B)).trans
  rw [sum_const,nsmul_eq_mul,←mul_div_assoc,←mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [z]

theorem room (d : k*k+k ≤ n) (v : M ≤ k) (S : s ∈ band n k M)
    (l : (B*B+50)*(R*R) ≤ 49*n) : FuseLocal.scale B R ≤ 3^s := by
  have t := (mem_Icc.mp S).1
  have e := Nat.mul_le_mul_right k v
  rw [add_mul,one_mul] at t
  exact (Nat.pow_le_pow_left (by decide : 2≤3) _).trans
    (Nat.pow_le_pow_right (by decide) (by omega))
#print axioms line
end
end FuseSlice
