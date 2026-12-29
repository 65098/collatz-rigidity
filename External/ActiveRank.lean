import ActiveWalk
namespace ActiveWalk

def rank (h : ℕ) (c : ℤ) :=
  Nat.findGreatest (fun k => (2:ℤ)^k ∣ c ∧ (2:ℤ)^k ∣ 3^h-1) (2*h)
theorem cap (h : ℕ) (c : ℤ) : rank h c ≤ 2*h := Nat.findGreatest_le _
theorem liftRank {h k : ℕ} {c : ℤ} (p : 0<h)
    (e : (2:ℤ)^k ∣ c) (f : (2:ℤ)^k ∣ 3^h-1) : k≤rank h c := by
  apply Nat.le_findGreatest _ (And.intro e f)
  have b : (2:ℤ)^k ≤ 3^h-1 :=
    Int.le_of_dvd (by have := one_lt_pow₀ (by decide : (1:ℤ)<3) p.ne';omega) f
  have a : (3:ℤ)^h≤2^(2*h) := by
    rw [pow_mul];exact pow_le_pow_left₀ (by decide) (by decide) _
  exact le_of_not_gt fun l => (not_lt_of_ge (show (2:ℤ)^k≤2^(2*h) by omega))
    (pow_lt_pow_right₀ (by decide) l)

theorem divides {h k : ℕ} {c : ℤ} (l : k≤rank h c) :
    (2:ℤ)^k ∣ c ∧ (2:ℤ)^k ∣ 3^h-1 := by
  have a : (2:ℤ)^rank h c ∣ c ∧ (2:ℤ)^rank h c ∣ 3^h-1 :=
    Nat.findGreatest_spec (P:=fun k => (2:ℤ)^k ∣ c ∧ (2:ℤ)^k ∣ 3^h-1) (Nat.zero_le (2*h)) (by simp)
  exact ⟨dvd_trans (pow_dvd_pow _ l) a.1, dvd_trans (pow_dvd_pow _ l) a.2⟩

theorem three (h : ℕ) : (3:ℤ)^h%2=1 := by
  induction h with
  | zero => decide
  | succ h ih => rw [pow_succ];omega
theorem fall {h : ℕ} {c : ℤ} (p : 0<h) (e : c%2=0) :
    rank h (c/2) + rank h ((3*c+1-3^h)/2) + 1 ≤ 2*rank h c := by
  let x := c/2
  let y := (3*c+1-3^h)/2
  have a : 2*x=c := by unfold x;omega
  have b : 2*y=3*c+1-3^h := by unfold y;have := three h;omega
  have t (k : ℕ) (f : (2:ℤ)^k ∣ 3*c) : (2:ℤ)^k ∣ c := by
    suffices ∀ z : ℤ, (2:ℤ)^k ∣ 3*z → (2:ℤ)^k ∣ z from this c f
    clear f
    induction k with
    | zero => simp
    | succ k ih =>
      intro z g
      rw [pow_succ'] at g ⊢
      have d := dvd_trans (dvd_mul_right _ _) g
      obtain ⟨w,rfl⟩ : (2:ℤ) ∣ z := by omega
      rw [mul_left_comm] at g
      exact mul_dvd_mul_left _ (ih w ((mul_dvd_mul_iff_left (by decide : (2:ℤ)≠0)).mp g))
  have u := divides (le_refl (rank h x))
  have v := divides (le_refl (rank h y))
  have i : rank h x≤rank h c := liftRank p (a ▸ (dvd_mul_of_dvd_right u.1 2)) u.2
  have j : rank h y≤rank h c := by
    apply liftRank p _ v.2;apply t
    rw [show 3*c=2*y+(3^h-1) by omega]
    exact dvd_add (dvd_mul_of_dvd_right v.1 _) v.2
  change rank h x + rank h y + 1 ≤ 2*rank h c
  by_contra! err
  have m := (divides (show rank h c≤rank h x by omega)).1
  have n := (divides (show rank h c≤rank h y by omega)).1
  have r : (2:ℤ)^(rank h c+1) ∣ c := by rw [pow_succ'];exact dvd_trans (mul_dvd_mul_left 2 m) (dvd_of_eq a)
  have s : (2:ℤ)^(rank h c+1) ∣ 3^h-1 := by
    rw [show (3:ℤ)^h-1=3*c-2*y by omega]
    exact dvd_sub (dvd_mul_of_dvd_right r _) (by rw [pow_succ'];exact mul_dvd_mul_left _ n)
  have := liftRank p r s
  omega
#print axioms fall
end ActiveWalk
