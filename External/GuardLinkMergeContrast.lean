-- Lean 4.30.0-rc2. Exact mixed difference for two rows and two columns.
import GuardLinkMergeMotion
namespace GuardLinkMergeContrast
open CrossScale Clock24 ForestGateFamily GuardDualTable GuardLinkMergeArm GuardLinkMergeCode
open GuardLinkMergeShift GuardLinkFlowReal StripPoolAfter GuardPackShape GuardLinkMergeMotion
variable {n r : ℕ} {D E : Data n} {t : Times n} {j k : Fin (n+1)} {b : Bool}
theorem ascending (a : 2^128≤n) (p : Ok E) (u : E.h j<E.h k) : digit E j<digit E k := by
  let B := 2^base n
  have y : X E k%B=X E j%B := by
    have h := (p.2 j).1.1
    unfold X prefixAt B
    rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ (by unfold base;omega : base n≤E.h k+1)),
      Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ (by unfold base;omega : base n≤E.h j+1))]
  have w : X E j<X E k := by
    have z : 2^E.h k≤X E k := by simpa [source] using (data a p k false).1
    exact (Nat.mod_lt _ (Nat.two_pow_pos (E.h j+1))).trans_le
      ((Nat.pow_le_pow_right (by decide) u).trans z)
  change X E j/B<X E k/B
  by_contra! e
  have f := Nat.mul_le_mul_left B e
  have := Nat.mod_add_div (X E k) B
  have := Nat.mod_add_div (X E j) B
  omega

theorem contrast (a : 2^128≤n) (p : Ok D) (q : Ok E) (h : Together D E t)
    (l : r≤base n) (u : E.h j<E.h k) (s : tally D b r<tally E b r) :
    let C := 2^(base n-r)*3^tally D b r
    let L := (3^(tally E b r-tally D b r)-1)*(digit E k-digit E j)
    2≤L ∧ node E k b r+node D j b r=node D k b r+node E j b r+C*L := by
  intro C L
  have v := ascending a q u
  have w : 3≤3^(tally E b r-tally D b r) :=
    Nat.pow_le_pow_right (by decide : 0<3) (by omega : 1≤tally E b r-tally D b r)
  constructor
  · exact (show 2=2*1 by decide).trans_le (Nat.mul_le_mul (by omega) (by omega))
  rw [(push p l j b).2,(push p l k b).2,(push q l j b).2,(push q l k b).2,
    GuardLinkMergeMotion.same p q h j,GuardLinkMergeMotion.same p q h k]
  have m : 3^tally E b r=3^tally D b r*3^(tally E b r-tally D b r) :=
    by rw [←pow_add,Nat.add_sub_of_le s.le]
  rw [m]
  unfold C L
  generalize 3^(tally E b r-tally D b r)=P at *
  have f : P=P-1+1 := by omega
  have g : digit E k=digit E k-digit E j+digit E j := by omega
  generalize P-1=Q at *
  generalize digit E k-digit E j=R at *
  rw [f,g]
  ring

theorem locked (a : 2^128≤n) (p : Ok D) (q : Ok E) (h : Together D E t)
    (l : r≤base n) (u : E.h j<E.h k) (b : Bool) :
    node E k b r+node D j b r=node D k b r+node E j b r ↔ tally D b r=tally E b r := by
  constructor
  · intro g
    rw [(push p l j b).2,(push p l k b).2,(push q l j b).2,(push q l k b).2,
      GuardLinkMergeMotion.same p q h j,GuardLinkMergeMotion.same p q h k] at g
    have w := Nat.mul_lt_mul_of_pos_left (ascending a q u) (Nat.two_pow_pos (base n-r))
    have f : 3^tally D b r=3^tally E b r := by
      rcases lt_trichotomy (3^tally D b r) (3^tally E b r) with e|e|e
      · nlinarith only [g,e,w]
      · exact e
      nlinarith only [g,e,w]
    exact Nat.pow_right_injective (by decide : 1<3) f
  exact fun e => flat p q h l b e k j
#print axioms contrast
#print axioms locked
end GuardLinkMergeContrast
