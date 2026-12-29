-- Lean 4.30.0-rc2. Amortise the dyadic valuation of 3^h-1 over all downward levels.
import ActiveBranch
namespace GuardRankFuel
open ActiveWalk
def fuel (h : ℕ) : ℕ := if h=0 then 0 else h+fuel (h/2)
termination_by h
decreasing_by omega

theorem recu (h : ℕ) : fuel h=h+fuel (h/2) := by
  by_cases v : h=0
  · subst h;simp
  rw [fuel,if_neg v]
theorem bound (h : ℕ) : fuel h≤2*h := by
  induction h using Nat.strong_induction_on with
  | h h ih =>
    by_cases v : h=0
    · subst h;rw [fuel];decide
    have := ih (h/2) (by omega)
    rw [recu h];omega

theorem mod4 (h : ℕ) : (3:ℤ)^h%4=1 ∨ (3:ℤ)^h%4=3 := by
  induction h with
  | zero => decide
  | succ h ih => rw [pow_succ];omega

theorem value {h k : ℕ} (v : 0<h) (p : (2:ℤ)^k∣3^h-1) :
    k+2*fuel (h-1) ≤ 2*fuel h := by
  induction h using Nat.strong_induction_on generalizing k with
  | h h ih =>
    rcases Nat.even_or_odd h with ⟨m,rfl⟩|⟨m,rfl⟩
    · have pos : 0<m := by omega
      have q := ih m (by omega) pos (k:=k-2)
      have a : 2*fuel (m-1)≤2*fuel m := by
        simpa using ih m (by omega) pos (k:=0) (by simp)
      have b : k≤2 ∨ (2:ℤ)^(k-2)∣3^m-1 := by
        by_cases e : k≤2
        · exact .inl e
        right
        rw [pow_add,show (3:ℤ)^m*3^m-1=(3^m-1)*(3^m+1) by ring,
          show k=k-2+2 by omega,pow_add] at p
        have f : ((3:ℤ)^m+1)%8≠0 := by
          have g (n : ℕ) : (3:ℤ)^n%8=1 ∨ (3:ℤ)^n%8=3 := by
            induction n with
            | zero => decide
            | succ n w => rw [pow_succ];omega
          have := g m;omega
        have strip (n : ℕ) {x y : ℤ} (d : (2:ℤ)^n*2^2∣x*y) (z : y%8≠0) :
            (2:ℤ)^n∣x := by
          induction n generalizing x with
          | zero => simp
          | succ n u =>
            rw [pow_succ',mul_assoc] at d
            have even : x%2=0 := by
              have j : (8:ℤ)∣x*y := by
                apply dvd_trans _ d
                rw [mul_left_comm]
                exact dvd_mul_left _ _
              have c : x*y%8=0 := Int.emod_eq_zero_of_dvd j
              rw [Int.mul_emod] at c
              have t : 0≤x%8 := by omega
              have l : x%8<8 := by omega
              by_contra! ne
              have : x%8=1 ∨ x%8=3 ∨ x%8=5 ∨ x%8=7 := by omega
              rcases this with a|a|a|a <;> rw [a] at c <;> omega
            have eq : x=2*(x/2) := by omega
            rw [eq,mul_assoc] at d
            have w := u ((mul_dvd_mul_iff_left (by decide : (2:ℤ)≠0)).mp d)
            rw [pow_succ',eq]
            exact mul_dvd_mul_left _ w
        exact strip (k-2) p f
      rw [recu (m+m-1),recu (m+m),show (m+m-1)/2=m-1 by omega,show (m+m)/2=m by omega]
      rcases b with e|e
      · omega
      have := q e;omega
    · have c : k<2 := by
        by_contra! l
        have e : (4:ℤ)∣3^(2*m+1)-1 := dvd_trans (pow_dvd_pow 2 l) p
        have g (n : ℕ) : (3:ℤ)^(2*n+1)%4=3 := by
          induction n with
          | zero => decide
          | succ n q => rw [show 2*(n+1)+1=2*n+1+2 by omega,pow_add];omega
        have := g m;omega
      rw [recu (2*m+1-1),recu (2*m+1),show (2*m+1-1)/2=m by omega,show (2*m+1)/2=m by omega]
      omega

theorem bank (h : ℕ) (c : ℤ) : rank (h+1) c+2*fuel h≤2*fuel (h+1) :=
  value (h:=h+1) (by omega) (divides (h:=h+1) (c:=c) le_rfl).2
#print axioms bank
end GuardRankFuel
