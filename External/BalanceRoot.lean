import UnitWordKernel

/-! An entire residue class of odd roots for each positive inverse word. -/
namespace BalanceRoot
open Finset UnitWord
variable {m Y : ℕ} {w : List ℕ}

theorem residue (l : w.length = m) (d : ∀ e ∈ w, 0<e) :
    ∃ a : ℕ, a%2=1 ∧ ∀ y : ℕ, y ≡ a [MOD 2*3^(m+1)] →
      y%2=1 ∧ legal y w ∧ endpoint y w %3 ≠ 0 := by
  let f := fun z : ℕ => if z%3=0 then (0:ℝ) else 1
  have p : Function.Periodic f (3^1) := by
    intro z
    simp [f]
  have h := kernel_mean d p
  have q := kernel_period d p
  rw [l,add_comm 1] at h q
  have e : mean 1 f = 2/3 := by
    norm_num [mean, f, sum_range_succ]
  have r : ∃ z, kernel w f z ≠ 0 := by
    by_contra! t
    rw [e, show mean (m+1) (kernel w f) = 0 by simp [mean,t]] at h
    exact (by positivity : (0:ℝ)<2/3/2^w.sum).ne h
  obtain ⟨z,hz⟩ := r
  obtain ⟨a,ha,v⟩ : ∃ a : ℕ, a%2=1 ∧ kernel w f a ≠ 0 := by
    by_cases o : z%2=1
    · exact ⟨z,o,hz⟩
    have j : Odd ((3:ℕ)^(m+1)) := Odd.pow (by decide : Odd (3:ℕ))
    have := Nat.odd_iff.mp j
    exact ⟨z+3^(m+1), by omega, by rwa [q]⟩
  refine ⟨a,ha,?_⟩
  intro y hy
  have g := hy.of_dvd (dvd_mul_left (3^(m+1)) 2)
  have s : kernel w f y ≠ 0 := by
    rw [←q.map_mod_nat y, show y % _ = _ from g, q.map_mod_nat a]
    exact v
  have t : legal y w := by
    by_contra h₁
    simp [kernel,h₁] at s
  refine ⟨(hy.of_dvd (dvd_mul_right 2 _)).trans (show a ≡ 1 [MOD 2] from ha),t,?_⟩
  intro c
  simp [kernel,t,f,c] at s


theorem interval {P L n : ℕ} (a : ℕ) (p : 0<P) (h : L+P*n ≤ Y) :
    ∃ A : Finset ℕ, A.card = n ∧ ∀ y ∈ A, L ≤ y ∧ y < Y ∧ y ≡ a [MOD P] := by
  let d := (a+P-L%P)%P
  have e : (L+d)%P=a%P := by
    have l := Nat.mod_lt L p
    unfold d
    rw [Nat.add_mod_mod,←Nat.mod_add_mod,show L%P+(a+P-L%P)=a+P by omega,Nat.add_mod_right]
  let g := fun i => L+d+P*i
  have u : Function.Injective g := by
    intro i j r
    exact Nat.eq_of_mul_eq_mul_left p (Nat.add_left_cancel r)
  refine ⟨(range n).image g,by rw [card_image_of_injective _ u,card_range],?_⟩
  intro y hy
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
  have m := Nat.mul_le_mul_left P (mem_range.mp hi)
  rw [Nat.succ_eq_add_one,mul_add,mul_one] at m
  have l : d<P := Nat.mod_lt _ p
  unfold g
  exact ⟨by omega,by omega,by unfold Nat.ModEq; rw [Nat.add_mul_mod_self_left,e]⟩

theorem collect (a : 100*9^m ≤ Y) (l : w.length = m) (d : ∀ e ∈ w, 0<e) :
    ∃ A : Finset ℕ, Y ≤ 100*9^m*A.card ∧ ∀ y ∈ A,
      Y-Y/(4*3^m) ≤ y ∧ y<Y ∧ y%2=1 ∧ legal y w ∧ endpoint y w %3 ≠ 0 := by
  obtain ⟨r,_,p⟩ := residue l d
  let n := Y/(24*9^m)
  have f : 2*3^(m+1)*n ≤ Y/(4*3^m) := by
    apply (Nat.le_div_iff_mul_le (by positivity)).mpr
    rw [show 2*3^(m+1)*n*(4*3^m)=24*9^m*n by
      rw [pow_succ,show (9:ℕ)=3*3 by decide,mul_pow];ring]
    exact Nat.mul_div_le _ _
  have b := Nat.div_le_self Y (4*3^m)
  obtain ⟨A,c,g⟩ := interval (Y:=Y) (L:=Y-Y/(4*3^m)) (P:=2*3^(m+1)) (n:=n) r
    (by positivity) (by omega)
  refine ⟨A,?_,fun y hy => ⟨(g y hy).1,(g y hy).2.1,p y (g y hy).2.2⟩⟩
  rw [c]
  have s : 1 ≤ n := (Nat.le_div_iff_mul_le (by positivity)).mpr (by omega)
  have v := Nat.mul_le_mul_left (9^m) s
  have h : Y < (n+1)*(24*9^m) :=
    (Nat.div_lt_iff_lt_mul (by positivity)).mp (Nat.lt_succ_self _)
  nlinarith only [v,h]

#print axioms residue
#print axioms interval
#print axioms collect
end BalanceRoot
