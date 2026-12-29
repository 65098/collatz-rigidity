-- Lean 4.30.0-rc2. One trajectory contributes at most 183 distinct scaled states to a narrow window.
import StripPoolDepth
namespace StripPoolVisit
open GuardDualFuture ForestGateFamily GuardDualTable StripPoolAfter StripPoolClock
open StripNearTest StripPreSpan StripPoolCharge FloorVisits CrossScale Clock24 Finset
noncomputable section
variable {n K x y z v t u r s p q : ℕ}
open StripPoolDepth Classical
variable {i j l m : ℕ}
def Narrow (n : ℕ) (V : Finset ℕ) := ∀ x∈V,∀ y∈V,Close (4*prec n) x y
def Visit (x t y : ℕ) := ∃ i≤t,∃ l : ℕ, y=2^l*run x i
def code (n x t i : ℕ) := odds (run x i) (t-i)/band n

theorem evenRun (h : odds x t=0) : 2^t*run x t=x := by
  induction t with
  | zero => simp [run]
  | succ t ih =>
    rw [odds] at h
    have e : 2*run x (t+1)=run x t := by
      rw [run]
      unfold T
      rw [if_pos (by omega : run x t%2=0)]
      omega
    rw [pow_succ,mul_assoc,e,ih (by omega)]

theorem suffix (L : Landing (2^height n) x z t) (p : i≤t) :
    Landing (2^height n) (run x i) z (t-i) :=
  ⟨by rw [←shifted,Nat.add_sub_of_le p,L.1],L.2.1,fun k b => by
    rw [←shifted];exact L.2.2 _ (by omega)⟩

theorem identify (a0 : 2^128≤n) (Z : z∈shell n) (L : Landing (2^height n) x z t)
    (d : t≤M n) (I : i≤t) (J : j≤t) (p : i≤j)
    (h : Close (4*prec n) (2^l*run x i) (2^m*run x j)) (s : code n x t i=code n x t j) :
    2^l*run x i=2^m*run x j := by
  have a := ChargeLanding.splitOdds (run x i) (j-i) (t-j)
  rw [show j-i+(t-j)=t-i by omega,←shifted,Nat.add_sub_of_le p] at a
  have w : odds (run x i) (t-i)-odds (run x j) (t-j)<band n := by
    unfold code at s
    have b : 0<band n := Nat.succ_pos _
    have e := Nat.mod_add_div (odds (run x i) (t-i)) (band n)
    rw [s] at e
    have := Nat.mod_add_div (odds (run x j) (t-j)) (band n)
    have := Nat.mod_lt (odds (run x i) (t-i)) b
    omega
  obtain ⟨q,r⟩ := rigid a0 Z (suffix L J) (suffix L I) (by omega) (by omega)
    (l:=m) (m:=l) ⟨h.2,h.1⟩ (by omega) w
  have b := evenRun (by omega : odds (run x i) (j-i)=0)
  rw [←shifted,Nat.add_sub_of_le p] at b
  rw [show m=l+(j-i) by omega,pow_add,mul_assoc,b]

theorem visits (a0 : 2^128≤n) (Z : z∈shell n) (L : Landing (2^height n) x z t)
    (d : t≤M n) {V : Finset ℕ} (h : Narrow n V) (v : ∀ y∈V,Visit x t y) : V.card≤183 := by
  unfold Visit at v
  choose! i u l e using v
  apply le_trans _ (card_range 183).le
  apply card_le_card_of_injOn (fun y => code n x t (i y))
  · intro y _
    apply mem_range.mpr
    apply (Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).mpr
    exact (ForestGateFiber.oddCount ..).trans_lt ((Nat.sub_le ..).trans_lt
      (d.trans_lt (capacity a0)))
  intro y Y z Z0 W
  rcases le_total (i y) (i z) with p|p
  · have H := h y Y z Z0
    rw [e y Y,e z Z0] at H ⊢
    exact identify a0 Z L d (u y Y) (u z Z0) p H W
  have H := h z Z0 y Y
  rw [e y Y,e z Z0] at H ⊢
  exact (identify a0 Z L d (u z Z0) (u y Y) p H W.symm).symm
#print axioms identify
#print axioms visits
end
end StripPoolVisit
