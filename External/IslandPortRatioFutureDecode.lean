-- Lean 4.30.0-rc2. A common slice of the true source controls every column after descent.
import GuardLinkMergeBoth
import IslandPortRatioFutureMerge
-- Adapted from GuardLinkMergeArm, GuardLinkMergeCode and GuardLinkMergeRoom.
namespace IslandPortRatioFutureArm
open ForestGateFamily GuardDualTable GuardLinkFlowReal CrossScale Clock24 FloorVisits
open ForestLotDescent
variable {n : ℕ} {D E : Data n} {j : Fin (n+1)} {b : Bool}
def low (n : ℕ) := 793*height n/1000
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

theorem hit (g : ∀ j b,∃ u≤height n,run (out D j b) u≤2^low n) (j : Fin (n+1)) (b : Bool) : ∃ t,Hit D j b t := by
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
end IslandPortRatioFutureArm

namespace IslandPortRatioFutureCode
open ForestGateFamily GuardDualTable GuardLinkFlowReal CrossScale Clock24 FloorVisits
open ForestLotDescent IslandPortRatioFutureArm
variable {n : ℕ} {D E : Data n}
abbrev Times (n : ℕ) := Fin (n+1) → Bool → ℕ
abbrev Slot (n : ℕ) := Fin (2*M n)
abbrev Key (n : ℕ) := Fin (2^width n) × GuardDualSync.Code n ×
    (Fin (n+1) → Bool → Slot n × Slot n × Slot n)
def key (D : Data n) (t : Times n) : Key n :=
  let f := fun x => (⟨x%(2*M n),Nat.mod_lt _ (by unfold M;omega)⟩ : Slot n)
  (⟨_,fits D⟩,GuardDualSync.key D,fun j b =>
    (f (t j b),f (odds (out D j b) (t j b)),f (run (out D j b) (t j b))))
def Together (D E : Data n) (t : Times n) :=
  GuardDualSync.same D E ∧ top D=top E ∧
  ∀ j b,Hit D j b (t j b) ∧ Hit E j b (t j b) ∧
    run (out D j b) (t j b)=run (out E j b) (t j b) ∧
    odds (out D j b) (t j b)=odds (out E j b) (t j b)

theorem decode (a : 2^128≤n) (p : Ok D) (q : Ok E) {t u : Times n}
    (r : ∀ j b,Hit D j b (t j b)) (s : ∀ j b,Hit E j b (u j b))
    (e : key D t=key E u) : Together D E t := by
  have w : top D=top E := congrArg (fun k : Key n => k.1.val) e
  have g := GuardDualSync.decode p q (show GuardDualSync.key D=GuardDualSync.key E from congrArg (fun k : Key n => k.2.1) e)
  refine ⟨g,w,?_⟩
  intro j b
  have h : height n<2*M n := by
    have := Nat.pow_le_pow_left (by omega : n+1≤n+2) 6
    unfold height M;omega
  have get (D : Data n) (v : Times n) (l : Hit D j b (v j b)) :
      let z := (key D v).2.2 j b
      (z.1.val,z.2.1.val,z.2.2.val)=(v j b,odds (out D j b) (v j b),run (out D j b) (v j b)%(2*M n)) := by
    exact Prod.ext (Nat.mod_eq_of_lt (l.1.trans_lt h))
      (Prod.ext (Nat.mod_eq_of_lt ((ForestGateFiber.oddCount ..).trans_lt (l.1.trans_lt h))) rfl)
  have d := get D t (r j b)
  rw [e] at d
  have m := d.symm.trans (get E u (s j b))
  simp only [Prod.mk.injEq] at m
  have y := s j b
  rw [←m.1] at y
  obtain ⟨eq,o,v⟩ := m
  rw [←eq] at o v
  have C : clock D j b=clock E j b ∧ odds (source D j b) (clock D j b)=odds (source E j b) (clock E j b) := by
    cases b
    · exact ⟨(g j).2.1,(g j).2.2.2.1⟩
    exact ⟨(g j).2.2.1,(g j).2.2.2.2⟩
  have P : odds (source D j b) (clock D j b+t j b)=odds (source E j b) (clock E j b+t j b) := by
    rw [ChargeLanding.splitOdds,ChargeLanding.splitOdds (source E j b),C.2,
      (data a p j b).2.1.1,(data a q j b).2.1.1,o]
  refine ⟨r j b,y,?_,o⟩
  have l := close a p q w (g j).1 (r j b) y C.1 P
  have l' := close a q p w.symm (g j).1.symm y (r j b) C.1.symm P.symm
  have v1 := Nat.mod_add_div (run (out D j b) (t j b)) (2*M n)
  have v2 := Nat.mod_add_div (run (out E j b) (t j b)) (2*M n)
  rcases lt_trichotomy (run (out D j b) (t j b)/(2*M n)) (run (out E j b) (t j b)/(2*M n)) with f|f|f
  · have i := Nat.mul_le_mul_left (2*M n) (Nat.succ_le_iff.mpr f)
    rw [Nat.mul_succ] at i;omega
  · rw [f,v] at v1;omega
  have i := Nat.mul_le_mul_left (2*M n) (Nat.succ_le_iff.mpr f)
  rw [Nat.mul_succ] at i;omega
#print axioms decode
end IslandPortRatioFutureCode

namespace IslandPortRatioFutureRoom
open ForestGateFamily GuardDualTable IslandPortRatioFutureArm IslandPortRatioFutureCode
open Finset Classical
def fee (n : ℕ) := width n+(6*(n+2)+4)*(11*(n+1))
theorem algebra (w m c n : ℕ) (b : 2*m≤2^c) :
    2^w*(m^(5*(n+1))*(((2*m*(2*m*(2*m)))^2)^(n+1)))≤2^(w+c*(11*(n+1))) := by
  have u : m≤2^c := by omega
  rw [pow_add 2 w]
  apply Nat.mul_le_mul_left
  apply (Nat.mul_le_mul (Nat.pow_le_pow_left u (5*(n+1)))
    (Nat.pow_le_pow_left (Nat.pow_le_pow_left (Nat.mul_le_mul b (Nat.mul_le_mul b b)) 2) (n+1))).trans
  simp only [←pow_mul,←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by ring_nf;omega)

theorem price (n : ℕ) : Fintype.card (Key n) ≤ 2^fee n := by
  let c := 6*(n+2)+4
  have b : 2*M n ≤ 2^c := by
    unfold c M
    rw [pow_add,pow_mul',show (2:ℕ)^4=16 by decide]
    have v := Nat.pow_le_pow_left (Nat.lt_two_pow_self : n+2<2^(n+2)).le 6
    have z : 0<(2^(n+2):ℕ)^6 := by positivity
    omega
  have u : M n≤2^c := by omega
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_prod,GuardDualSync.size]
  simp only [Slot,Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,GuardDualSync.cost]
  exact algebra (width n) (M n) c n b

#print axioms price
end IslandPortRatioFutureRoom
