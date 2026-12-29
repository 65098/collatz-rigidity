import FloorGoodForest

/-! Uniform first entrance into a fixed low interval through any prescribed
odd unit, preserving its permanent minimum. -/
namespace FloorPrefixForest
open Finset Filter CrossScale Clock24 FloorGoodMass Q1Retention UnitBudget FloorAtomTail

theorem scale {X z : ℕ} (p : 0<z) (l : z≤X) : ∃ j : ℕ, X ≤ 2^j*z ∧ 2^j*z ≤ 2*X := by
  have a : ∃ j : ℕ, X ≤ 2^j*z :=
    ⟨X,Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_right _ p)⟩
  refine ⟨Nat.find a,Nat.find_spec a,?_⟩
  cases e : Nat.find a with
  | zero => simp; omega
  | succ j =>
    have h := Nat.find_min a (show j < Nat.find a by omega)
    rw [pow_succ',mul_assoc]
    omega

theorem unit {z : ℕ} (u : z%3 ≠ 0) (j : ℕ) : (2^j*z)%3 ≠ 0 := by
  induction j with
  | zero => simpa
  | succ j ih =>
    rw [pow_succ',mul_assoc]
    omega

theorem parent : ∃ C I : ℕ, ∀ X z : ℕ, 1≤X → z%2=1 → z%3 ≠ 0 → z≤X →
    ∃ y : ℕ, y%2=1 ∧ (X+4)*2^500 < y ∧ y ≤ C*X ∧ S y=z ∧
      ∀ i ≥ I, 1/4 ≤ UnitWord.G 500 i y := by
  obtain ⟨m,a,I,g⟩ := FloorGoodCylinder.cylinder
  refine ⟨2^(2*3^m+505)*2,I,?_⟩
  intro X z hX o u hz
  obtain ⟨j,lw,up⟩ := scale (by omega : 0<z) hz
  let b := 2^j*z
  obtain ⟨y,e,p,r,l,t⟩ := UnitCylinder.lift m a (2^505*b) (unit (unit u j) 505)
  have w : 3*y+1 = 2^(e+1+505)*b := by
    rw [pow_add,pow_succ',mul_assoc,mul_assoc,←t]
    unfold T
    split <;> omega
  refine ⟨y,p,?_,?_,?_,fun i h => g i h y r⟩
  · have f := Nat.mul_le_mul_right b (Nat.pow_le_pow_right (by decide : 0<2)
      (show 506≤e+1+505 by omega))
    rw [←w] at f
    change X ≤ b at lw
    omega
  · have f := Nat.mul_le_mul_right b (Nat.pow_le_pow_right (by decide : 0<2)
      (Nat.add_le_add_right l 505))
    rw [←w] at f
    rw [mul_assoc]
    apply le_trans _ (Nat.mul_le_mul_left _ up)
    change y ≤ 2^(2*3^m+505)*b
    omega
  · have d (k : ℕ) : oddPart (2^k*z)=z := by
      induction k with
      | zero => simpa using od z o
      | succ k ih => rw [pow_succ',mul_assoc,ev,ih]
    unfold b at t
    rw [S,t,←mul_assoc,←mul_assoc,←pow_add,←pow_add,d]

theorem minimum_eq {x z j X : ℕ} (r : x%2=1) (l : z≤X)
    (p : S^[j] x=z) (u : ∀ i<j, X<S^[i] x) : minimum x=minimum z := by
  obtain ⟨d,_,e⟩ := reach x (by omega) j
  apply le_antisymm
  · let a := Classical.choose (TimedMinimum.attain z)
    have w := min_le x (d+a)
    rw [shifted,e,p] at w
    exact w
  have v (i : ℕ) : minimum z ≤ S^[i] x := by
    by_cases h : i<j
    · exact (min_le z 0).trans (l.trans (u i h).le)
    obtain ⟨k,w⟩ := Nat.exists_eq_add_of_le (show j ≤ i by omega)
    rw [w,Nat.add_comm,Function.iterate_add_apply,p]
    obtain ⟨t,_,f⟩ := reach z (p ▸ orbitPos x (by omega) j) k
    exact (min_le z t).trans f.le
  suffices ∀ i, minimum z ≤ run x i from this _
  intro i
  apply le_trans _ (PeriodSpine.strip 0 _).2
  rw [Q3ShellOdd.project,od x r]
  exact v _

theorem forest : ∃ C : ℕ, 0<C ∧ ∀ X z : ℕ, 1≤X → z%2=1 → z%3 ≠ 0 → z≤X →
    ∀ᶠ n : ℕ in atTop, ∃ A : Finset ℕ, (∀ x ∈ A, x%2=1 ∧ x<2^(11*(8*n+500)) ∧
      (∃ j, S^[j] x=z ∧ ∀ i<j, X<S^[i] x) ∧ minimum x=minimum z) ∧
      (n:ℝ)/(8*(C:ℝ)*X) ≤ ∑ x ∈ A, 1/(x:ℝ) := by
  obtain ⟨C,I,w⟩ := parent
  refine ⟨C+1,by omega,?_⟩
  intro X z pX oz uz lz
  obtain ⟨y,o,t,r,v,h⟩ := w X z pX oz uz lz
  have f : (z+4)*2^500 < y :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.add_le_add_right lz _)) t
  filter_upwards [eventually_ge_atTop I,eventually_ge_atTop y] with n u zn
  let m := 8*n+500
  let J := Ico n (2*n)
  refine ⟨J.biUnion (fun i => sources y i m),?_,?_⟩
  · intro x hx
    obtain ⟨i,_,a⟩ := mem_biUnion.mp hx
    obtain ⟨_,_,_,p,q,_⟩ := mem.mp a
    have e := (FloorGoodForest.first o f v a).1
    have d : ∀ j<depth i+1, X<S^[j] x := fun j l => above o t a j (by omega)
    exact ⟨q,p,⟨_,e,d⟩,minimum_eq q lz e d⟩
  rw [sum_biUnion (FloorGoodForest.disjoint_sources o f v J m)]
  have d : (8:ℝ)*y ≤ 8*((C+1:ℕ):ℝ)*X := by
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact_mod_cast (r.trans (Nat.mul_le_mul_right X (Nat.le_succ C)))
  apply le_trans (b:=∑ _i ∈ J, (1:ℝ)/(8*y))
  · rw [sum_const,nsmul_eq_mul,←mul_div_assoc,mul_one,show J.card=n by
      unfold J; rw [Nat.card_Ico]; omega]
    have p : 0<y := by omega
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) d
  apply sum_le_sum
  intro i hi
  obtain ⟨l,q⟩ := mem_Ico.mp hi
  exact mass o ((zn.trans l).trans_lt Nat.lt_two_pow_self)
    (by unfold m; omega) (h i (u.trans l))

#print axioms parent
#print axioms minimum_eq
#print axioms forest
end FloorPrefixForest
