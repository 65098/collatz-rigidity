import ActiveTail
namespace ActiveWalk.Sharp
-- A deliberately loose valuation envelope. Doubling costs at most two.
def v (n : ℕ) : ℕ :=
  if n=0 then 0 else if n%2=1 then 1 else v (n/2) + 2
termination_by n
decreasing_by omega
theorem oddV (n : ℕ) : v (2*n+1)=1 := by
  rw [v,if_neg (by omega),if_pos (by omega)]
theorem evenV (n : ℕ) (p : 0<n) : v (2*n)=v n+2 := by
  rw [v,if_neg (by omega),if_neg (by omega),show 2*n/2=n by omega]

private theorem residue (n : ℕ) : ((3:ℤ)^(2*n))%8=1 := by
  induction n with
  | zero => decide
  | succ n ih => rw [Nat.mul_succ,pow_add];omega

theorem valuation (n k : ℕ) (p : 0<n) (d : (2:ℤ)^k ∣ 3^n-1) : k≤v n := by
  induction n using Nat.strong_induction_on generalizing k with
  | h n ih =>
    by_cases o : n%2=1
    · rw [show n=2*(n/2)+1 by omega,oddV]
      by_contra! g
      have a : (4:ℤ) ∣ 3^n-1 := dvd_trans (pow_dvd_pow (2:ℤ) (by omega : 2≤k)) d
      rw [show n=2*(n/2)+1 by omega,pow_succ] at a
      have := residue (n/2)
      omega
    let j := n/2
    have m : n=2*j := by unfold j;omega
    have q : 0<j := by omega
    rw [m,evenV j q]
    rw [m,Nat.mul_comm 2 j,pow_mul,show ((3:ℤ)^j)^2-1=(3^j+1)*(3^j-1) by ring] at d
    by_cases t : k≤2
    · omega
    have u : ((3:ℤ)^j+1)%8=2 ∨ ((3:ℤ)^j+1)%8=4 := by
      have := residue (j/2)
      rcases (show j=2*(j/2) ∨ j=2*(j/2)+1 by omega) with e|e
      · rw [e];omega
      · rw [e,pow_succ];omega
    have w : (2:ℤ)^(k-2)∣3^j-1 := by
      have f (l : ℕ) (x y : ℤ) (a : (2:ℤ)^(l+2) ∣ x*y)
          (b : x%8=2 ∨ x%8=4) : (2:ℤ)^l ∣ y := by
        induction l generalizing y with
        | zero => simp
        | succ l hk =>
          have z : (8:ℤ)∣x*y := dvd_trans (pow_dvd_pow (2:ℤ) (by omega : 3≤l.succ+2)) a
          have c : (2:ℤ)∣y := by
            have e := Int.emod_eq_zero_of_dvd z
            rw [Int.mul_emod] at e
            rcases b with o|o <;> rw [o] at e <;> omega
          obtain ⟨r,rfl⟩ := c
          rw [show l.succ+2=l+2+1 by omega,pow_succ',mul_left_comm x] at a
          rw [pow_succ']
          exact mul_dvd_mul_left _ (hk r ((mul_dvd_mul_iff_left (by decide : (2:ℤ)≠0)).mp a))
      apply f _ _ _ _ u
      rwa [Nat.sub_add_cancel (by omega)]
    have := ih j (by omega) _ q w
    omega

theorem rankV (n : ℕ) (c : ℤ) : rank n c ≤ v n := by
  by_cases p : 0<n
  · exact valuation _ _ p (divides (le_refl (rank n c))).2
  · have := cap n c;omega

def total (n : ℕ) := ∑ i ∈ Finset.range n, v (i+1)
theorem add (n : ℕ) : total (n+1)=total n+v (n+1) := Finset.sum_range_succ _ _
theorem twice (n : ℕ) : total (2*n)=total n+3*n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,add,add,oddV,ih,add n,show 2*n+1+1=2*(n+1) by omega,evenV _ (by omega)]
    omega
theorem sumV (n : ℕ) : total n≤3*n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases z : n=0
    · subst n;simp [total]
    have s := ih (n/2) (by omega)
    rcases (show n=2*(n/2) ∨ n=2*(n/2)+1 by omega) with e|e
    · rw [e,twice];omega
    · rw [e,add,twice,oddV];omega
#print axioms rankV
#print axioms sumV
end ActiveWalk.Sharp
