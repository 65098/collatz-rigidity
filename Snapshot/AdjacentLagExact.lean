-- Lean 4.19 / 4.30.0-rc2. All short certificates on Candidates lift.
import AdjacentLagRoot
namespace AdjacentLagExact
open AdjacentLagRoot AdjacentLagWindow CrossScale Clock24 SummitResidue
open GuardSparse GuardSwitch GuardTwo GateTest

theorem disparity {x y d : Nat} (p : x<2*y)
    (e : run x d=run y d) (l : odds x d<odds y d) : Large x d := by
  obtain ⟨a,f,_⟩ := RealWindow.offset y d
  rw [← e] at f
  have u := Nat.mul_le_mul_right y (Nat.pow_le_pow_right (by decide : 0<3) l)
  rw [Nat.pow_succ',Nat.mul_assoc] at u
  have v := Nat.mul_lt_mul_of_pos_left p (Nat.pow_pos (by decide : 0<3) (n:=odds x d))
  rw [Nat.mul_left_comm (3^_) 2] at v
  unfold Large;omega

theorem end0 {x d L : Nat} (l : 4≤x) (b : 2^L≤x)
    (e : run x d=run (x+1) d) (o : odds x d≠odds (x+1) d) :
    L≤d ∧ 2^(d-L)*run x d<3^(d-L+1) := by
  rcases Nat.lt_or_gt_of_ne o with v|v
  · have t := disparity (by omega) e v
    have := scarce b t
    exact ⟨by omega,endpoint t (by omega)⟩
  · have t := disparity (by omega) e.symm v
    have := scarce (by omega : 2^L≤x+1) t
    rw [e];exact ⟨by omega,endpoint t (by omega)⟩

theorem delayed0 {a d : Nat} (g : Candidates a)
    (h : run (left a) d=run (left a+1) d)
    (o : odds (left a) d≠odds (left a+1) d) :
    a.log2≤d ∧ a<6*3^(d-a.log2) := by
  have c := g.1
  unfold Four at c
  have p : 4≤left a := by unfold left;omega
  have u : a%3≠0 := by omega
  have v : a≤left a := by unfold left;omega
  have l := Nat.le_trans (Nat.log2_self_le (by omega : a≠0)) v
  obtain ⟨k,z⟩ := end0 p l h o
  have e : left a+1=T a := by unfold left T;split <;> omega
  have high : a≤run a a.log2 := Nat.le_of_not_gt fun w =>
    g.2 _ w (GateTest.unit a a.log2 u) 0 (by omega) a.log2 (Nat.le_refl _) rfl
  have link : run (run a a.log2) (d+1-a.log2)=run (left a) d := by
    rw [← shifted,Nat.add_sub_of_le (by omega),Nat.add_comm d 1,shifted,h,e];rfl
  have j := OddCharge.ordered (run a a.log2) (d+1-a.log2)
  unfold OddCharge.base OddCharge.top at j
  rw [link] at j
  have y : a≤2^(d+1-a.log2)*run (left a) d :=
    Nat.le_trans high (Nat.le_trans (Nat.le_mul_of_pos_left _
      (Nat.pow_pos (by decide : 0<3))) j)
  rw [show d+1-a.log2=d-a.log2+1 by omega,Nat.pow_succ',Nat.mul_assoc] at y
  rw [Nat.pow_succ'] at z
  exact ⟨k,by omega⟩

theorem balancedMod (x d : Nat) :
    (run x d=run (x+1) d ∧ odds x d=odds (x+1) d) ↔ ¬Bad d (x%2^d) := by
  obtain ⟨u,r⟩ := DeepFork.shadow (x%2^d) (x/2^d) d
  obtain ⟨w,t⟩ := DeepFork.shadow (x%2^d+1) (x/2^d) d
  rw [Nat.mod_add_div] at u r
  rw [Nat.add_right_comm,Nat.mod_add_div] at w t
  unfold Bad;rw [Classical.not_not,r,t,u,w]
  by_cases e : odds (x%2^d) d=odds (x%2^d+1) d
  · simp [e]
  · simp [e]

theorem full {a D : Nat} (g : Candidates a) (l : 6*3^(D+1-a.log2)≤a) :
    (∃ d≤D, ∃ δ, (δ=0 ∨ δ=1) ∧ run (left a) d=run (left a+1) (d+δ)) ↔
      ¬Bad D (left a%2^D) := by
  rw [short g l,← balancedMod]
  refine ⟨fun e => ⟨e,?_⟩,fun p => p.1⟩
  apply Classical.byContradiction
  intro h
  have z := (delayed0 g e h).2
  have := Nat.mul_le_mul_left 6 (Nat.pow_le_pow_right (by decide : 0<3)
    (show D-a.log2≤D+1-a.log2 by omega))
  omega

theorem lift {a D : Nat} (g : Candidates a) (l : 6*3^(D+1-a.log2)≤a)
    (p : ∃ d≤D, ∃ δ, (δ=0 ∨ δ=1) ∧ run (left a) d=run (left a+1) (d+δ))
    (x : Nat) (e : x%2^D=left a%2^D) : run x D=run (x+1) D := by
  have z := (full g l).mp p
  rw [← e,← balancedMod] at z
  exact z.1
#print axioms delayed0
#print axioms full
#print axioms lift
end AdjacentLagExact
