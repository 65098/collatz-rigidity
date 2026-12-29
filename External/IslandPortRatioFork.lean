-- Lean 4.30.0-rc2. Fork at the first nonshared low bit.
import IslandPortRatioOrder
import PathBudget
namespace IslandPortRatioFork
open CrossScale Clock24 IslandPortRatioProduct IslandPortRatioReduced IslandPortRatioOrder
def raw (x t : ℕ) := (U x (x+1) t:ℤ)-U (x+1) x t
theorem same (x d t : ℕ) :
    raw (x+2^t*d) t=raw x t ∧ odds (x+2^t*d) t=odds x t ∧
    odds (x+2^t*d+1) t=odds (x+1) t := by
  have e := DeepFork.shadow x d t
  have f := DeepFork.shadow (x+1) d t
  rw [add_right_comm x]
  refine ⟨?_,e.1,f.1⟩
  unfold raw U
  rw [add_right_comm x (2^t*d) 1,e.1,e.2,f.1,f.2]
  push_cast;ring
theorem inherit {x y t : ℕ} (e : x%2^t=y%2^t) :
    raw x t=raw y t ∧ odds x t=odds y t ∧ odds (x+1) t=odds (y+1) t := by
  have a := same (x%2^t) (x/2^t) t
  have b := same (y%2^t) (y/2^t) t
  rw [Nat.mod_add_div,e] at a
  rw [Nat.mod_add_div] at b
  exact ⟨a.1.trans b.1.symm,a.2.1.trans b.2.1.symm,a.2.2.trans b.2.2.symm⟩
theorem exactDiff {x y t : ℕ} (e : x%2^t=y%2^t) : diff x t=diff y t := by
  obtain ⟨a,b,c⟩ := inherit e
  unfold raw at a
  rw [← factorize,← factorize,b,c] at a
  exact mul_left_cancel₀ (by positivity : (3:ℤ)^min (odds y t) (odds (y+1) t)≠0) a
theorem flip {x y t : ℕ} (e : x%2^t=y%2^t) (f : x%2^(t+1)≠y%2^(t+1)) :
    run x t%2+run y t%2=1 := by
  have a := (DeepFork.shadow (x%2^t) (x/2^t) t).2
  have b := (DeepFork.shadow (y%2^t) (y/2^t) t).2
  rw [Nat.mod_add_div,e] at a
  rw [Nat.mod_add_div] at b
  have o : 3^odds (y%2^t) t%2=1 := by rw [Nat.pow_mod];simp
  have v : x/2^t%2≠y/2^t%2 := by
    intro r
    exact f (by rw [pow_succ,Nat.mod_mul,e,r,Nat.mod_mul])
  rw [a,b,Nat.add_mod,Nat.mul_mod,o,one_mul,Nat.add_mod (run (y%2^t) t) (_*(y/2^t)),Nat.mul_mod,o,one_mul]
  omega
theorem step (x t : ℕ) :
    2*raw x (t+1) =
    3^(run x t%2)*3^(run (x+1) t%2)*raw x t+
    3^odds (x+1) t*3^(run (x+1) t%2)*((run x t%2:ℕ):ℤ)-
    3^odds x t*3^(run x t%2)*((run (x+1) t%2:ℕ):ℤ) := by
  have a (z : ℕ) : 2*(T z:ℤ)=3^(z%2)*(z:ℤ)+((z%2:ℕ):ℤ) := by
    unfold T;split
    next h => rw [h];simp;omega
    next h => rw [show z%2=1 by omega];simp;omega
  unfold raw U
  rw [odds,odds,run,run]
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  rw [mul_sub,mul_left_comm 2,mul_left_comm 2,a,a,pow_add,pow_add]
  ring
theorem odd3 (a : ℕ) : (3:ℤ)^a%2=1 := by
  have h := (show (3:ℤ) ≡ 1 [ZMOD 2] by decide).pow a
  rw [one_pow] at h;exact h
theorem minus {a b k : ℕ} (p : (2:ℤ)^(k+2) ∣ 3^b-3^a) :
    2^k ∣ b-a+(a-b) := by
  have h {a b : ℕ} (v : a≤b) (u : (2:ℤ)^(k+2) ∣ 3^b-3^a) : 2^k ∣ b-a := by
    apply order
    apply cancel (odd3 a)
    rwa [sub_mul,one_mul,← pow_add,Nat.sub_add_cancel v]
  rcases le_total a b with e|e
  · rw [Nat.sub_eq_zero_of_le e,add_zero];exact h e p
  rw [Nat.sub_eq_zero_of_le e,zero_add];exact h e (by rw [← neg_sub];exact dvd_neg.mpr p)

theorem plus (a b : ℕ) : ¬(8:ℤ)∣3^a+3^b := by
  have z (i : ℕ) : (3:ℤ)^i%8=1 ∨ (3:ℤ)^i%8=3 := by
    induction i with
    | zero => decide
    | succ i ih =>
      rw [pow_succ,Int.mul_emod];rcases ih with h|h <;> rw [h] <;> decide
  rw [Int.dvd_iff_emod_eq_zero,Int.add_emod]
  rcases z a with h|h <;> rcases z b with g|g <;> rw [h,g] <;> decide

theorem clash {a b k : ℕ} {D : ℤ} (l : 1≤k)
    (p : (2:ℤ)^(k+2) ∣ 3*D+3^b) (q : (2:ℤ)^(k+2) ∣ 3*D-3^a) : False := by
  apply plus b a
  apply dvd_trans (pow_dvd_pow (2:ℤ) (by omega : 3≤k+2))
  convert dvd_sub p q using 1
  ring
theorem twin {a b k : ℕ} {D : ℤ} (p : (2:ℤ)^(k+2) ∣ D)
    (q : (2:ℤ)^(k+2) ∣ 3*3*D+3^b*3-3^a*3) : 2^k ∣ b-a+(a-b) := by
  apply minus
  apply cancel (odd3 1)
  convert dvd_sub q (dvd_mul_of_dvd_right p (3*3)) using 1
  ring

theorem fork {x y t k : ℕ} (l : 1≤k) (e : x%2^t=y%2^t) (f : x%2^(t+1)≠y%2^(t+1))
    (p : (2:ℤ)^(k+1) ∣ diff x (t+1)) (q : (2:ℤ)^(k+1) ∣ diff y (t+1)) :
    2^k ∣ gap x t := by
  have s {z : ℕ} (m : (2:ℤ)^(k+1) ∣ diff z (t+1)) :
      (2:ℤ)^(k+2) ∣ 2*raw z (t+1) := by
    rw [pow_succ',raw,← factorize];exact mul_dvd_mul_left 2 (dvd_mul_of_dvd_right m _)
  have a := s p
  have b := s q
  rw [step] at a b
  have c := flip e f
  have d := flip (x:=x+1) (y:=y+1) (t:=t) (by rw [Nat.add_mod,Nat.add_mod y,e])
    (by intro m;apply f; exact Nat.ModEq.add_right_cancel' 1 m)
  obtain ⟨i,j,h⟩ := inherit e
  rw [← i,← j,← h] at b
  unfold gap
  rcases show run x t%2=0 ∧ run y t%2=1 ∨ run x t%2=1 ∧ run y t%2=0 by omega with ⟨u,v⟩|⟨u,v⟩ <;>
    rcases show run (x+1) t%2=0 ∧ run (y+1) t%2=1 ∨ run (x+1) t%2=1 ∧ run (y+1) t%2=0 by omega with ⟨w,z⟩|⟨w,z⟩ <;>
    simp only [u,v,w,z,pow_zero,pow_one,Nat.cast_zero,Nat.cast_one,mul_zero,mul_one,one_mul,
      add_zero,sub_zero] at a b
  · exact twin a b
  · exact False.elim (clash l b a)
  · exact False.elim (clash l a b)
  exact twin b a
#print axioms fork
end IslandPortRatioFork
