-- Lean 4.30.0-rc2. A common slice of the true source controls every column after descent.
import ForestLotMerge
import GuardLinkDigitFamily
namespace GuardLinkMergeArm
open ForestGateFamily GuardDualTable GuardLinkFlowReal CrossScale Clock24 FloorVisits
open ForestLotDescent
variable {n : ℕ} {D E : Data n} {j : Fin (n+1)} {b : Bool}
def low (n : ℕ) := 91*height n/100
def cut (n : ℕ) := (n+1)^6-low n
def width (n : ℕ) := (n+2)^6+1-cut n
def top (D : Data n) := prefixAt D.y ((n+2)^6)/2^cut n

theorem project (p : Ok D) (j : Fin (n+1)) :
    X D j/2^cut n=top D%2^(D.h j+1-cut n) := by
  have l := (p.2 j).1
  have g : cut n≤D.h j+1 := by unfold cut;have := l.1;omega
  have t : prefixAt D.y ((n+2)^6)%2^(D.h j+1)=X D j :=
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by have := l.2;omega))
  rw [←t]
  conv_lhs => arg 1;arg 2;rw [show D.h j+1=cut n+(D.h j+1-cut n) by omega,pow_add]
  rw [Nat.mod_mul_right_div_self];rfl

theorem fits (D : Data n) : top D<2^width n := by
  apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
  have := Nat.pow_le_pow_left (by omega : n+1≤n+2) 6
  rw [←pow_add,show width n+cut n=(n+2)^6+1 by unfold width cut;omega]
  exact Nat.mod_lt _ (Nat.two_pow_pos _)

def Hit (D : Data n) (j : Fin (n+1)) (b : Bool) (t : ℕ) :=
  t≤height n ∧ Landing (2^low n) (out D j b) (run (out D j b) t) t

theorem hit (g : Good D) (j : Fin (n+1)) (b : Bool) : ∃ t,Hit D j b t := by
  obtain ⟨u,h,l⟩ := g j b
  obtain ⟨t,p,m⟩ := FloorUnion.least (P:=fun i => run (out D j b) i≤2^low n) ⟨u,l⟩
  exact ⟨t,(m u l).trans h,rfl,p,fun i v => lt_of_not_ge fun e => v.not_ge (m i e)⟩

theorem join (a : 2^128≤n) (p : Ok D) {t : ℕ} (r : Hit D j b t) :
    Landing (2^low n) (source D j b) (run (out D j b) t) (clock D j b+t) := by
  have L := (data a p j b).2.1
  refine ⟨by rw [shifted,L.1],r.2.2.1,?_⟩
  intro i h
  rcases lt_or_ge i (clock D j b) with e|e
  · exact (Nat.pow_le_pow_right (by decide : 0<2) (by unfold low;omega : low n≤height n)).trans_lt (L.2.2 i e)
  rw [show i=clock D j b+(i-clock D j b) by omega,shifted,L.1]
  exact r.2.2.2 _ (by omega)

theorem close (a : 2^128≤n) (p : Ok D) (q : Ok E) (v : top D=top E)
    (h : D.h j=E.h j) {t : ℕ} (r : Hit D j b t) (s : Hit E j b t)
    (c : clock D j b=clock E j b)
    (o : odds (source D j b) (clock D j b+t)=odds (source E j b) (clock E j b+t)) :
    run (out D j b) t < run (out E j b) t+2*M n := by
  have W := project p j
  rw [h,v,←project q j] at W
  have m := Nat.mod_add_div (X D j) (2^cut n)
  rw [W] at m
  have m' := Nat.mod_add_div (X E j) (2^cut n)
  have f := Nat.mod_lt (X D j) (Nat.two_pow_pos (cut n))
  have x : source D j b≤source E j b+2^cut n := by unfold source;omega
  have L := join a p r
  rw [c] at L o
  have y := data a q j b
  have z := GuardPackSpace.window L o (join a q s) rfl y.1 x
  have l := (q.2 j).1.1
  rw [show low n+cut n-E.h j=0 by unfold cut;unfold low height;omega,pow_zero] at z
  have := ForestGateFiber.oddCount (source E j b) (clock E j b+t)
  have := y.2.2.2
  have := r.1
  have := Nat.pow_le_pow_left (by omega : n+1≤n+2) 6
  unfold M height at *
  omega
#print axioms close
end GuardLinkMergeArm
