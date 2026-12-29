import SyracuseBalance
namespace SyracusePair
open Finset Classical Clock24 CrossScale Erdos1135.Tao SyracuseBalance
noncomputable section

def hit (s : ℕ) (z : Z s) (a x : ℕ) : ℝ :=
  if a = s ∧ (x : Z s) = z then 1 else 0

theorem lift3 (s x : ℕ) :
    3*(((x:Z s).val:ℕ):Z (s+1)) = 3*(x:Z (s+1)) := by
  have e : (((x:Z s).val:ℕ):Z s) = (x:Z s) := ZMod.natCast_zmod_val _
  have a := (ZMod.natCast_eq_natCast_iff _ _ _).mp e
  have u := a.mul_left' 3
  rw [←pow_succ'] at u
  simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr u

theorem up (s x : ℕ) (h : x%2=1) :
    (T x:Z (s+1)) = syracStep s (x:Z s) 1 := by
  have u : 2*T x = 3*x+1 := by unfold T;split <;> omega
  apply (two ..).mp
  unfold syracStep
  have a : (2:Z (s+1)) * (2:Z (s+1))⁻¹ = 1 := by
    rw [mul_comm]
    simpa using taoZModThreePow_inv_two_pow_mul (s+1) 1
  simp only [PNat.val_ofNat,pow_one,←mul_assoc,a,one_mul,lift3]
  exact_mod_cast congrArg (fun i : ℕ => (i:Z (s+1))) u

def upSum (s : ℕ) (z : Z (s+1)) (a x : ℕ) : ℝ :=
  ∑ y : Z s, if syracStep s y 1 = z then hit s y a x else 0

theorem evalUp (s : ℕ) (z : Z (s+1)) (a x : ℕ) :
    upSum s z a x = if a=s ∧ syracStep s (x:Z s) 1 = z then 1 else 0 := by
  unfold upSum
  rw [sum_eq_single (x:Z s)]
  · by_cases p : a=s <;> simp [hit,p]
  · intro y _ e
    simp [hit,Ne.symm e]
  simp

theorem childE (s : ℕ) (z : Z s) (a x : ℕ) (e : x%2=0) :
    hit s z (a+x%2) (T x) = hit s (2*z) a x := by
  have u : 2*T x = x := by unfold T;split <;> omega
  have f : 2*(T x:Z s) = (x:Z s) := by simpa using congrArg (fun i : ℕ => (i:Z s)) u
  have g : (T x:Z s) = z ↔ (x:Z s) = 2*z := by rw [←f,two]
  simp only [hit,e,add_zero,g]

theorem childO (s : ℕ) (z : Z (s+1)) (a x : ℕ) (e : x%2=1) :
    hit (s+1) z (a+x%2) (T x) = upSum s z a x := by
  simp [evalUp,hit,up s x e,e]

theorem congrE (s : ℕ) (z : Z s) (a x : ℕ) :
    hit s z a (x+3^a) = hit s z a x := by
  by_cases u : a = s
  · subst a
    simp [hit]
  simp [hit,u]

theorem pair (s : ℕ) (z : Z (s+1)) (v t : ℕ) :
    hit (s+1) z (odds v (t+1)) (run v (t+1)) +
      hit (s+1) z (odds (2^t+v) (t+1)) (run (2^t+v) (t+1)) =
    hit (s+1) (2*z) (odds v t) (run v t) + upSum s z (odds v t) (run v t) := by
  let a := odds v t
  let x := run v t
  have e := DeepFork.shadow v 1 t
  rw [mul_one,mul_one] at e
  rw [add_comm (2^t),odds,run,odds,run,e.1,e.2]
  have b : 3^a%2=1 := by rw [Nat.pow_mod];simp
  have j : upSum s z a (x+3^a) = upSum s z a x := by simp only [upSum,congrE]
  rcases (show x%2=0 ∧ (x+3^a)%2=1 ∨ x%2=1 ∧ (x+3^a)%2=0 by omega) with ⟨p,q⟩|⟨p,q⟩
  · rw [childE _ _ _ _ p,childO _ _ _ _ q,j]
  · rw [childO _ _ _ _ p,childE _ _ _ _ q,congrE,add_comm]

#print axioms pair
end
end SyracusePair
