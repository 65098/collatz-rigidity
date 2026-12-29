-- Lean 4.30.0-rc2. All columns have one row permutation at every time up to base.
import GuardLinkMergeOrder
namespace GuardLinkMergeMotion
open CrossScale Clock24 ForestGateFamily GuardDualTable GuardLinkMergeArm GuardLinkMergeCode
open GuardLinkMergeShift GuardLinkFlowReal StripPoolAfter GuardPackShape
variable {n r : ℕ} {D E : Data n} {t : Times n}

def raw (D : Data n) (b : Bool) := D.y%2^base n + if b then 1 else 0
def digit (D : Data n) (j : Fin (n+1)) := X D j/2^base n
def state (D : Data n) (b : Bool) (r : ℕ) := run (raw D b) r
def tally (D : Data n) (b : Bool) (r : ℕ) := odds (raw D b) r
def node (D : Data n) (j : Fin (n+1)) (b : Bool) (r : ℕ) := run (source D j b) r

theorem push (p : Ok D) (l : r≤base n) (j : Fin (n+1)) (b : Bool) :
    odds (source D j b) r=tally D b r ∧
    node D j b r=state D b r+3^tally D b r*(2^(base n-r)*digit D j) := by
  have h := (p.2 j).1.1
  have w : X D j%2^base n=D.y%2^base n :=
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ (by unfold base;omega))
  have g := Nat.mod_add_div (X D j) (2^base n)
  rw [w] at g
  have e : source D j b=raw D b+2^r*(2^(base n-r)*digit D j) := by
    rw [←mul_assoc,←pow_add,Nat.add_sub_of_le l]
    unfold source raw digit
    omega
  unfold node tally state
  rw [e]
  exact DeepFork.shadow _ _ _

theorem same (p : Ok D) (q : Ok E) (h : Together D E t) (j : Fin (n+1)) :
    digit D j=digit E j := by
  have v := project p j
  rw [h.2.1,(h.1 j).1,←project q j] at v
  have e : base n=GuardLinkMergeArm.cut n+(base n-GuardLinkMergeArm.cut n) := by
    unfold base GuardLinkMergeArm.cut;omega
  unfold digit
  rw [e,pow_add,←Nat.div_div_eq_div_mul,←Nat.div_div_eq_div_mul,v]

theorem order (a : 2^128≤n) (p : Ok D) (q : Ok E) (h : Together D E t)
    (l : r≤base n) (j : Fin (n+1)) (b : Bool)
    (s : Strong n (out D j b) (out E j b)) :
    (tally D b r<tally E b r → 5*node D j b r<4*node E j b r) ∧
    (node D j b r<node E j b r ↔ tally D b r<tally E b r ∨
      tally D b r=tally E b r ∧ offset D<offset E) := by
  have C : clock D j b=clock E j b ∧ odds (source D j b) (clock D j b)=odds (source E j b) (clock E j b) := by
    cases b
    · exact ⟨(h.1 j).2.1,(h.1 j).2.2.2.1⟩
    exact ⟨(h.1 j).2.2.1,(h.1 j).2.2.2.2⟩
  have u : r<clock D j b := l.trans_lt (by
    have z := ForestQuietClock.long a p j
    cases b
    · exact z.1
    exact z.2)
  have P := data a p j b
  have Q := (data a q j b).2.1
  obtain ⟨c,o⟩ := C
  rw [←c] at Q o
  have m := P.2.2.2
  have v := (GuardLinkFlowClock.scale a (p.2 j).1).1
  have f := GuardLinkMergeOrder.lex a s (by unfold M;omega) (by omega) P.2.1 Q o u
  have g := displacement p q h j b
  have e : source D j b<source E j b ↔ offset D<offset E := by omega
  rw [(push p l j b).1,(push q l j b).1,e] at f
  exact f

theorem flat (p : Ok D) (q : Ok E) (h : Together D E t) (l : r≤base n) (b : Bool)
    (e : tally D b r=tally E b r) (j k : Fin (n+1)) :
    node E j b r+node D k b r=node D j b r+node E k b r := by
  rw [(push p l j b).2,(push p l k b).2,(push q l j b).2,(push q l k b).2,
    same p q h j,same p q h k,e]
  omega
#print axioms order
#print axioms flat
end GuardLinkMergeMotion
