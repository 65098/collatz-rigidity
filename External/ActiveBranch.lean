import ActiveCost
import SummitTree
import AdjacentSmall
namespace ActiveWalk
open SummitTree CrossScale Clock24

def Rep (a b : Arm) (s : S) :=
  b.p=a.p+s.1 ∧ (b.x:ℤ)=3^s.1*(a.x:ℤ)+s.2
def MatchState (a b : Arm) (s : S) := Rep a b s ∨ Rep b a s

theorem arrive {a b : Arm} {h : ℕ} {c : ℤ} (p : Rep a b (h,c)) (i : ℕ) :
    (val b i:ℤ)=3^h*(val a i:ℤ)+c := by
  obtain ⟨x,y⟩ := p
  simp only at x y
  unfold val
  push_cast
  rw [x,y,pow_add]
  ring
theorem move (x : ℕ) :
    2*(T x:ℤ)=(if x%2=0 then (x:ℤ) else 3*x+1) := by
  unfold T;split <;> omega

set_option maxHeartbeats 600000 in
theorem advance {a b : Arm} {s : S} (f : Rep a b s) (i : ℕ) :
    MatchState (step a i) (step b i) (if val a i%2=0 then L s else R s) := by
  rcases s with ⟨h,c⟩
  have z := arrive f i
  have p : b.p=a.p+h := f.1
  generalize ex : val a i=x at *
  generalize ey : val b i=y at *
  have e : y%2=(x+c)%2 := by
    have v := congrArg (fun u : ℤ => u%2) z
    change ((y:ℤ)%2)=(3^h*(x:ℤ)+c)%2 at v
    rw [Int.add_emod,Int.mul_emod,three,one_mul,Int.emod_emod,← Int.add_emod] at v
    omega
  have l := move x
  have r := move y
  have od := three h
  simp only [MatchState, Rep, step,ex,ey,L,R]
  by_cases d : c%2=0
  · simp only [d,if_true]
    left
    by_cases u : x%2=0
    · have v : y%2=0 := by omega
      rw [if_pos u] at l;rw [if_pos v] at r
      have w := congrArg (fun n : ℤ => 3^h*n) l
      dsimp only at w;rw [mul_left_comm] at w
      rw [if_pos u];simp only
      constructor <;> omega
    · have v : y%2≠0 := by omega
      rw [if_neg u] at l;rw [if_neg v] at r
      have w := congrArg (fun n : ℤ => 3^h*n) l
      dsimp only at w;rw [mul_left_comm,mul_add,mul_left_comm _ 3,mul_one] at w
      rw [if_neg u];simp only
      constructor <;> omega
  simp only [d,if_false]
  by_cases u : x%2=0
  · have v : y%2≠0 := by omega
    rw [if_pos u] at l;rw [if_neg v] at r
    have w := congrArg (fun n : ℤ => 3^h*n) l
    dsimp only at w;rw [mul_left_comm] at w
    rw [if_pos u]
    left;simp only [pow_succ',mul_assoc]
    constructor <;> omega
  have v : y%2=0 := by omega
  rw [if_neg u] at l;rw [if_pos v] at r
  rw [if_neg u]
  cases h with
  | zero =>
    right;simp only [if_true,pow_one]
    rw [pow_zero,one_mul] at z
    constructor <;> omega
  | succ h =>
    left;simp only [Nat.succ_ne_zero,if_false,Nat.add_sub_cancel]
    have w := congrArg (fun n : ℤ => 3^h*n) l
    dsimp only at w;rw [mul_left_comm,mul_add,mul_left_comm _ 3,mul_one] at w
    rw [pow_succ',mul_assoc] at z
    have m := three h
    constructor <;> omega

theorem flip (a : Arm) : val a 0%2=0 ↔ val a 1%2≠0 := by
  have h (k : ℕ) : 3^k%2=1 := by
    induction k with
    | zero => decide
    | succ k ih => rw [pow_succ];omega
  simp only [val,mul_zero,add_zero,mul_one]
  have := h a.p
  omega
#print axioms advance
end ActiveWalk
