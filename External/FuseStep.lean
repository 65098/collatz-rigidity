import FuseLimit
namespace FuseStep
open FuseState CrossScale Classical
noncomputable section
def link (w : State) (x y : ℕ) := (y:ℤ)=3^w.1*x+w.2
def swap (w : State) (i : ℕ) := i=1 ∧ w.1=0 ∧ w.2%2≠0
def out (w : State) (i : ℕ) := if i=0 then lo w else hi w

theorem parity (w : State) (x y : ℕ) (e : link w x y) :
    (y:ℤ)%2 = ((x:ℤ)+w.2)%2 := by
  unfold link at e
  rw [e,Int.add_emod,Int.mul_emod,FuseState.parity,one_mul,Int.add_emod (x:ℤ)]
  simp

theorem evenT (x : ℕ) (e : (x:ℤ)%2=0) : 2*(T x:ℤ)=x := by
  rw [T,if_pos (show x%2=0 by omega)]
  omega

theorem oddT (x : ℕ) (e : (x:ℤ)%2=1) : 2*(T x:ℤ)=3*x+1 := by
  rw [T,if_neg (show x%2≠0 by omega)]
  omega

theorem update (w : State) (x y : ℕ) (e : link w x y) :
    if swap w (x%2) then link (out w (x%2)) (T y) (T x)
    else link (out w (x%2)) (T x) (T y) := by
  obtain ⟨h,c⟩ := w
  have t := parity (h,c) x y e
  change (y:ℤ)=3^h*x+c at e
  change (y:ℤ)%2=((x:ℤ)+c)%2 at t
  have r := FuseState.parity h
  by_cases a : x%2=0
  · have f := evenT x (by omega)
    have g := congrArg (fun z => (3:ℤ)^h*z) f
    simp only at g
    simp only [a,swap,out,lo,link,if_true,if_false,zero_ne_one,false_and]
    by_cases u : c%2=0
    · rw [if_pos u]
      have j := evenT y (by omega)
      simp only
      rw [mul_left_comm] at g
      omega
    rw [if_neg u]
    have j := oddT y (by omega)
    simp only
    rw [mul_left_comm] at g
    rw [pow_succ',mul_assoc]
    omega
  have b : x%2=1 := by omega
  have f := oddT x (by omega)
  simp only [b,swap,out,hi,link,one_ne_zero,if_false,true_and]
  by_cases u : c%2=0
  · have j := oddT y (by omega)
    simp only [u,ne_eq,not_true_eq_false,and_false,if_false,if_true]
    have g := congrArg (fun z => (3:ℤ)^h*z) f
    simp only [mul_add,mul_one,mul_left_comm ((3:ℤ)^h) (2:ℤ),mul_left_comm ((3:ℤ)^h) (3:ℤ)] at g
    omega
  have j := evenT y (by omega)
  cases h with
  | zero =>
    simp only [u,ne_eq,not_false_eq_true,and_self,if_false,if_true,pow_one]
    rw [pow_zero,one_mul] at e
    omega
  | succ h =>
    simp only [u,Nat.succ_ne_zero,false_and,if_false,Nat.add_sub_cancel]
    have g := congrArg (fun z => (3:ℤ)^h*z) f
    simp only [mul_add,mul_one,mul_left_comm ((3:ℤ)^h) (2:ℤ),mul_left_comm ((3:ℤ)^h) (3:ℤ)] at g
    rw [pow_succ',mul_assoc] at e
    have t0 := FuseState.parity h
    omega
end
end FuseStep
