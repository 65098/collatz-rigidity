-- Lean 4.30.0-rc2. A genuine shared word locks both outputs with no prescribed odd counts.
import GuardLinkFlowClock
namespace GuardLinkFlowReal
open ForestGateFamily FloorVisits Clock24 IslandPortGateDest ForestGateUniversal
open GuardLinkFlowAvoid StripGateClock StripTriStamp StripPreSpan StripPoolAfter
open Classical GuardDualTable IslandPortRatioPoolWord GuardLinkFlowClock
noncomputable section
variable {n H : ℕ} {D E : Data n} {j l : Fin (n+1)}
theorem prefixWord (d : Ok D) (j : Fin (n+1)) :
    X D j/2^IslandPortRatioPoolWord.cut n=word D%2^(D.h j+1-IslandPortRatioPoolWord.cut n) := by
  have h := (d.2 j).1
  have e : IslandPortRatioPoolWord.cut n≤D.h j+1 := by unfold IslandPortRatioPoolWord.cut;have := h.1;omega
  have q : D.h j+1-IslandPortRatioPoolWord.cut n≤IslandPortRatioPoolWord.bits n := by
    unfold IslandPortRatioPoolWord.bits;have := h.2;omega
  unfold word X prefixAt
  rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 q)]
  conv_lhs => arg 1;arg 2;rw [show D.h j+1=IslandPortRatioPoolWord.cut n+(D.h j+1-IslandPortRatioPoolWord.cut n) by omega,pow_add]
  rw [Nat.mod_mul_right_div_self]

def source (D : Data n) (j : Fin (n+1)) (b : Bool) := X D j + if b then 1 else 0
def clock (D : Data n) (j : Fin (n+1)) (b : Bool) := if b then D.t j else D.m j
def out (D : Data n) (j : Fin (n+1)) (b : Bool) := if b then D.v j else D.z j
theorem data (_a : 2^128≤n) (d : Ok D) (j : Fin (n+1)) (b : Bool) :
    2^D.h j≤source D j b ∧ Landing (2^height n) (source D j b) (out D j b) (clock D j b) ∧
      0<clock D j b ∧ clock D j b≤6*(n+2)^6 := by
  obtain ⟨h,s,L,R,t,u,_⟩ := d.2 j
  have v := StripGateDual.edgeOf (Finset.mem_filter.mp s).1
  have lo : 2^D.h j≤X D j := (Finset.mem_filter.mp v).2.1
  have z : height n<D.h j := by have := h.1;unfold height;omega
  have x : 2^D.h j≤source D j b := lo.trans (Nat.le_add_right ..)
  have w : Landing (2^height n) (source D j b) (out D j b) (clock D j b) := by
    cases b
    · exact L
    exact R
  refine ⟨x,w,?_,?_⟩
  · by_contra! e
    have y := w.1.trans_le w.2.1
    rw [Nat.eq_zero_of_le_zero e] at y
    exact (Nat.pow_lt_pow_right (by decide : 1<2) z).not_ge (x.trans y)
  apply le_trans _ (Nat.mul_le_mul_left 6 h.2)
  cases b
  · exact t
  exact u

theorem lock (a : 2^128≤n) (d : Ok D) (e : Ok E) (h : D.h j=E.h l)
    (w : word D=word E) (b c : Bool) (t : clock D j b=clock E l c) :
    odds (source D j b) (clock D j b)=odds (source E l c) (clock E l c) ∧
    ¬Strong n (out D j b) (out E l c) ∧
    (out D j b%radix n=out E l c%radix n → out D j b=out E l c) := by
  have u := prefixWord d j
  rw [w,h,←prefixWord e l] at u
  obtain ⟨x,p,r,s⟩ := data a d j b
  obtain ⟨y,q,_,_⟩ := data a e l c
  rw [←h] at y
  rw [←t] at q ⊢
  have k : 2^IslandPortRatioPoolWord.cut n≤2^GuardLinkFlowClock.width n (D.h j) := by
    apply Nat.pow_le_pow_right (by decide)
    have := (d.2 j).1.1
    unfold IslandPortRatioPoolWord.cut GuardLinkFlowClock.width;omega
  have g := Nat.mod_add_div (X D j) (2^IslandPortRatioPoolWord.cut n)
  rw [u] at g
  have := Nat.mod_add_div (X E l) (2^IslandPortRatioPoolWord.cut n)
  have := Nat.mod_lt (X D j) (Nat.two_pow_pos (IslandPortRatioPoolWord.cut n))
  have := Nat.mod_lt (X E l) (Nat.two_pow_pos (IslandPortRatioPoolWord.cut n))
  apply rigid a (d.2 j).1 p q r s x y <;> unfold source <;> split_ifs <;> omega
#print axioms lock
end
end GuardLinkFlowReal
