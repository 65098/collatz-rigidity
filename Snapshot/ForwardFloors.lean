-- Lean 4.19 / 4.30.0-rc2
import PrimitiveRoots
namespace ForwardFloors
open PrimitiveRoots FloorBand FloorUnion CrossScale Clock24 OddCharge WordCover
open Classical

theorem pull (P : Nat → Prop) (d t : Nat) :
    tally (fun x => P (run x t)) (2^d) ≤ 2^t*tally P (2^(d+t)) := by
  induction t generalizing d with
  | zero => simp [run]
  | succ t ih =>
    have m : tally (fun x => P (run x (t+1))) (2^d) ≤
        2*tally (fun x => P (run x t)) (2^(d+1)) := by
      apply sumCover _ _ (fun y x => T x=y)
      · intro i l p
        refine ⟨T i,?_,?_,rfl⟩
        · rw [Nat.pow_succ];unfold T;split <;> omega
        · rw [Nat.add_comm,shifted] at p
          exact p
      · intro y _ _
        apply cover _ (fun j x => T x=y ∧ x%2=j)
        · intro i _ a;exact ⟨_,Nat.mod_lt i (by decide : 0<2),a,rfl⟩
        · rintro j _ x _ z _ ⟨a,h⟩ ⟨b,g⟩
          simp only [T,h,g] at a b
          split at a <;> split at b <;> omega
    apply Nat.le_trans m
    rw [show 2^t.succ=2*2^t from Nat.pow_succ',Nat.mul_assoc,show d+t.succ=d+1+t by omega]
    exact Nat.mul_le_mul_left _ (ih _)

def depth (B t : Nat) := 42*(B+t)
def Good (B d t x : Nat) :=
  Core (radius (d+t) (depth B t)) (9*depth B t) (run x t)

theorem cost (B d t : Nat) (g : 9*depth B t≤d+t) :
    2^(B+t)*tally (fun x => ¬Good B d t x) (2^d) ≤ 22*2^d := by
  let k := depth B t
  let P := fun y => ¬Core (radius (d+t) k) (9*k) y
  have a := Nat.mul_le_mul_left (20^k) (pull P d t)
  rw [Nat.mul_left_comm (20^k)] at a
  have b := Nat.le_trans a (Nat.mul_le_mul_left (2^t) (prefLoss k (d+t) g))
  have u : 2^(B+t)*2^t*2^t*19^k≤20^k := by
    rw [← Nat.pow_add,← Nat.pow_add]
    apply Nat.le_trans (Nat.mul_le_mul_right (19^k)
      (Nat.pow_le_pow_right (by decide : 0<2) (show B+t+t+t≤3*(B+t) by omega)))
    unfold k depth
    rw [Nat.pow_mul,Nat.pow_mul,Nat.pow_mul,← Nat.mul_pow]
    exact Nat.pow_le_pow_left (by decide) _
  apply Nat.le_of_mul_le_mul_left _ (show 0<20^k from Nat.pow_pos (by decide))
  rw [Nat.mul_left_comm]
  apply Nat.le_trans (Nat.mul_le_mul_left _ b)
  rw [Nat.pow_add 2 d t]
  apply Nat.le_trans _ (Nat.mul_le_mul_right (22*2^d) u)
  exact Nat.le_of_eq (by ac_rfl)

def Miss (B d t m x : Nat) := ∃ j, t≤j ∧ j<t+m ∧ ¬Good B d j x

theorem uniform (B d t m : Nat) (h : 9*depth B (t+m)≤d) :
    2^(B+t)*tally (Miss B d t m) (2^d) ≤ 44*2^d := by
  induction m generalizing t with
  | zero =>
    have z (x : Nat) : ¬Miss B d t 0 x := by unfold Miss;omega
    simp [tally,bit,if_neg (z _),Competition.empty]
  | succ m ih =>
    have a : tally (Miss B d t (m+1)) (2^d) ≤
        tally (fun x => ¬Good B d t x) (2^d)+tally (Miss B d (t+1) m) (2^d) := by
      unfold tally
      rw [← TripleAverage.add]
      apply HubVariance.mono
      intro x _
      by_cases p : Miss B d t (m+1) x
      · obtain ⟨j,g,r,u⟩ := p
        by_cases q : j=t
        · subst j;simp [bit,u];split <;> omega
        · have w : Miss B d (t+1) m x := ⟨j,by omega,by omega,u⟩
          simp [bit,w];split <;> omega
      · simp [bit,p]
    have b := ih (t+1) (by rw [show t+1+m=t+m.succ by omega];exact h)
    rw [← Nat.add_assoc,Nat.pow_succ,Nat.mul_right_comm] at b
    have c := cost B d t (by unfold depth at *;omega)
    have v := Nat.mul_le_mul_left (2^(B+t)) a
    rw [Nat.mul_add] at v
    omega

theorem drop {B d t x : Nat} (h : Good B d t x) (u : x%3≠0)
    {y i : Nat} (p : run y i=run x t) :
    ∃ z, z%3≠0 ∧ z<y ∧ z=run x (t+9*depth B t) := by
  refine ⟨_,GateTest.unit x _ u,?_,rfl⟩
  rw [shifted]
  exact Nat.lt_of_lt_of_le h.2 (Nat.le_of_not_lt (fun l => h.1 ⟨y,l,i,p⟩))
#print axioms uniform
#print axioms drop
end ForwardFloors

namespace ForwardFloors
open PrimitiveRoots FloorBand FloorUnion CrossScale Clock24 OddCharge WordCover
open Classical
def Falling (B m x : Nat) := ∀ t<m, ∀ y i, run y i=run x t →
    ∀ j, t+9*depth B t≤j → ∃ z, z%3≠0 ∧ z<y ∧ ∃ r, run z r=run x j

theorem falls {B d m x : Nat} (h : ¬Miss B d 0 m x) (u : x%3≠0) :
    Falling B m x := by
  intro t l y i e j g
  have a : Good B d t x := Classical.byContradiction fun p =>
    h ⟨t,Nat.zero_le _,by omega,p⟩
  obtain ⟨z,q,f,w⟩ := drop a u e
  exact ⟨z,q,f,j-(t+9*depth B t),by rw [w,← shifted,Nat.add_sub_of_le g]⟩

theorem retain (P : Nat → Prop) (u : ∀ x, P x → x%3≠0)
    (C B d m : Nat) (g : 9*depth B m≤d) (b : 88*C≤2^B)
    (l : 2^d≤C*tally P (2^d)) :
    2^d≤2*C*tally (fun x => P x ∧ Falling B m x) (2^d) := by
  have a : tally P (2^d) ≤ tally (fun x => P x ∧ Falling B m x) (2^d) +
       tally (Miss B d 0 m) (2^d) := by
    unfold tally
    rw [← TripleAverage.add]
    apply HubVariance.mono
    intro i _
    by_cases p : P i
    · by_cases v : Miss B d 0 m i
      · simp [bit,p,v]
      · simp [bit,p,falls v (u i p)]
    · simp [bit,p]
  have e := Nat.le_trans (Nat.mul_le_mul_right (tally (Miss B d 0 m) (2^d)) b)
    (uniform B d 0 m (by simpa using g))
  rw [Nat.mul_assoc] at e
  have f := Nat.le_trans l (Nat.mul_le_mul_left C a)
  rw [Nat.mul_add] at f
  rw [Nat.mul_assoc]
  omega
#print axioms retain
end ForwardFloors
