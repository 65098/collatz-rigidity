import Mathlib.Tactic
namespace CoreNextFold
theorem split {b n m v w : ℕ} (h : b^n*v=b^m*w) (hv : ¬b ∣ v) (hw : ¬b ∣ w)
    (p : 0<b) : n=m ∧ v=w := by
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => simpa using h
    | succ m =>
      simp only [pow_zero,one_mul,pow_succ',mul_assoc] at h
      exact (hv ⟨_,h⟩).elim
  | succ n ih =>
    cases m with
    | zero =>
      simp only [pow_zero,one_mul,pow_succ',mul_assoc] at h
      exact (hw ⟨_,h.symm⟩).elim
    | succ m =>
      rw [pow_succ',pow_succ',mul_assoc,mul_assoc] at h
      obtain ⟨rfl,rfl⟩ := ih (Nat.eq_of_mul_eq_mul_left p h)
      exact ⟨rfl,rfl⟩

theorem folded (s t v w : ℕ) (hv : ¬4 ∣ v) (hw : ¬4 ∣ w)
    (a : (146449+2^48*3^4*(4^s*v))%243=1)
    (b : (139105+2^59*3^3*(4^t*w))%243=1) :
    1+16*3^(21+s)*v=1+16*3^(27+t)*w ↔ 4^s*v=4096*(4^t*w) := by
  have u : ¬3 ∣ v := by
    rintro ⟨k,rfl⟩
    rw [←mul_assoc (4^s), Nat.mul_comm (4^s) 3, mul_assoc 3] at a
    rw [←mul_assoc (2^48*3^4), Nat.add_mod, Nat.mul_mod, show (2^48*3^4*3)%243=0 by decide,zero_mul,Nat.zero_mod,add_zero] at a
    exact absurd a (by decide)
  have z : ¬3 ∣ w := by
    rintro ⟨k,rfl⟩
    rw [←mul_assoc (4^t), Nat.mul_comm (4^t) 3, mul_assoc 3] at b
    have c := congrArg (fun x : ℕ => x%81) b
    dsimp only at c
    rw [Nat.mod_mod_of_dvd _ (by decide : 81 ∣ 243),←mul_assoc (2^59*3^3), Nat.add_mod, Nat.mul_mod, show (2^59*3^3*3)%81=0 by decide,zero_mul,Nat.zero_mod,add_zero] at c
    exact absurd c (by decide)
  clear a b
  constructor
  · intro eq
    rw [mul_assoc,mul_assoc] at eq
    obtain ⟨e,rfl⟩ := split (Nat.eq_of_mul_eq_mul_left (by decide : 0<16)
      (Nat.add_left_cancel eq)) u z (by decide)
    rw [show s=6+t by omega,pow_add,mul_assoc,show (4:ℕ)^6=4096 by decide]
  · intro eq
    rw [show 4096=4^6 by decide,←mul_assoc,←pow_add] at eq
    obtain ⟨rfl,rfl⟩ := split eq hv hw (by decide)
    rw [show 21+(6+t)=27+t by omega]
#print axioms split
#print axioms folded
end CoreNextFold
