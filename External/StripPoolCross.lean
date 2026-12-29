-- Lean 4.30.0-rc2. Mixed differences of actual rows from two distinct later tables.
import StripPoolReturn
import ForestJumpUniform
namespace StripPoolCross
open GuardLinkPoolPhase GuardLinkWordTight GuardLinkWordBand GuardLinkJumpSafe GuardLinkJump
open ForestGateFamily ForestPoolPairs IslandPortRatioPoolWord IslandPortRatioPoolMatch
open IslandPortRatioPalette IslandPortRatioRelay GuardDualTable GuardDualSlope StripTriStamp
open GuardLinkPoolOrder Finset Classical
noncomputable section
variable {n : ℕ} {P Q R : Pair n} {x y X Y : ℕ}
def coord (Q R : Pair n) (X Y : ℕ) := (baseX Q X:ℤ)-baseX R Y
def change (P Q R : Pair n) (x y X Y : ℕ) (j : Col n) (b : Bool) :=
  disp P j b x y/(m P j b:ℤ) ≠ (a Q j b:ℤ)*coord Q R X Y/(m Q j b:ℤ)
def recd (Q : Pair n) := GuardDualStrip.record (row Q)
theorem params (k : key P=key Q) (j : Col n) (b : Bool) :
    a P j b=a Q j b ∧ m P j b=m Q j b := by
  have K : tag (row P) j=tag (row Q) j := congrArg (fun c : Key n => (c.2 j).2) k
  cases b
  · exact ⟨congrArg (fun v : Tag => 3^v.1.1.2) K,congrArg (fun v : Tag => 2^v.1.1.1) K⟩
  exact ⟨congrArg (fun v : Tag => 3^v.1.2.2) K,congrArg (fun v : Tag => 2^v.1.2.1) K⟩

theorem identical (q : real Q) (r : real R) (h : key Q=key R) (e : recd Q=recd R)
    (j : Col n) (b : Bool) :
    flag Q j b=flag R j b ∧ offset Q j b=offset R j b := by
  have ok {P : Pair n} (p : real P) : Ok (row P) := (p.1.2.2.2.2.2.2.1 _ p.2.2).2.2.1.1
  obtain ⟨l,c⟩ := GuardDualStrip.decode (ok q) (ok r) e
  have w : (row Q).h j=(row R).h j := congrArg (fun k : Key n => (k.2 j).1) h
  constructor
  · unfold flag GuardDualStrip.add;rw [w,l]
  cases b;exact (c j).1;exact (c j).2.1

theorem across (q : real Q) (r : real R) (h : key Q=key R) (e : recd Q=recd R)
    (s : X∈rows Q) (t : Y∈rows R) (j : Col n) (b : Bool) :
    (a Q j b:ℤ)*coord Q R X Y =
      (m Q j b:ℤ)*((value Q j b X:ℤ)-value R j b Y)+((rem0 Q j b X:ℤ)-rem0 R j b Y) := by
  obtain ⟨A,M⟩ := params h j b
  obtain ⟨f,o⟩ := identical q r h e j b
  have p := Nat.mod_add_div (a Q j b*(baseX Q X+flag Q j b)) (m Q j b)
  have u := Nat.mod_add_div (a R j b*(baseX R Y+flag R j b)) (m R j b)
  rw [formula q s,formula r t]
  unfold coord rem0
  rw [←A,←M,←f,←o]
  rw [←A,←M,←f] at u
  zify at p u;push_cast
  linarith only [p,u]

theorem closeness (a0 : 2^128≤n) (p : real P) (s : x∈rows P) (t : y∈rows P)
    {d} (l : (2:ℤ)^d*|delta P Q x X-delta P R y Y|<2^cut n) (j) (b) :
    tight (slot P x y j b) (diff P x y) (coord Q R X Y) (2^d) (radix n) := by
  constructor
  · have f : diff P x y-coord Q R X Y=delta P Q x X-delta P R y Y := by
      unfold diff coord delta;ring
    have u := (slot P x y j b).ha
    rw [f,abs_mul,abs_of_pos u,mul_left_comm]
    exact (mul_lt_mul_of_pos_left l u).trans_le (slope a0 p j b)
  have H := congrArg Prod.snd ((info p t j).2.trans (info p s j).2.symm)
  have w : Nat.ModEq (radix n) (value P j b y) (value P j b x) := by
    cases b
    · exact congrArg (fun v : Tag => v.2.2.1) H
    exact congrArg (fun v : Tag => v.2.2.2) H
  exact Nat.modEq_iff_dvd.mp w

theorem iffJump (p : real P) (q : real Q) (r : real R)
    (k : key P=key Q) (g : key Q=key R) (e : recd Q=recd R)
    (s : x∈rows P) (t : y∈rows P) (S : X∈rows Q) (T : Y∈rows R)
    {j : Col n} {b : Bool} (h : value P j b x=value Q j b X)
    (w : value P j b y=value R j b Y) :
    change P Q R x y X Y j b ↔ jump (slot P x y j b) (diff P x y) (coord Q R X Y) := by
  have u := across q r g e S T j b
  obtain ⟨A,M⟩ := params k j b
  rw [←A,←M,←h,←w] at u
  have L := GuardLinkPoolPhase.identity p s t j b
  have pos0 : (0:ℤ)<m P j b := by exact_mod_cast pos P j b
  have l0 : (rem0 Q j b X:ℤ)<m P j b := by rw [M];exact_mod_cast Nat.mod_lt _ (pos Q j b)
  have r0 : (rem0 R j b Y:ℤ)<m P j b := by
    rw [M,(params g j b).2];exact_mod_cast Nat.mod_lt _ (pos R j b)
  have d : (a P j b:ℤ)*coord Q R X Y/(m P j b:ℤ)=
      (value P j b x:ℤ)-value P j b y-(if rem0 Q j b X<rem0 R j b Y then 1 else 0) := by
    rw [u,add_comm,Int.add_mul_ediv_left _ _ pos0.ne']
    split
    · have l := Int.ediv_eq_zero_of_lt (show (0:ℤ)≤(rem0 Q j b X:ℤ)-rem0 R j b Y+m P j b by omega)
        (show (rem0 Q j b X:ℤ)-rem0 R j b Y+m P j b<m P j b by omega)
      rw [Int.add_ediv_of_dvd_right (dvd_refl _),Int.ediv_self pos0.ne'] at l;omega
    rw [Int.ediv_eq_zero_of_lt (by omega) (by omega),zero_add,sub_zero]
  unfold change
  rw [rounded p s t,←A,←M,d]
  change (a P j b:ℤ)*diff P x y=_ at L
  simp only [order,decide_eq_true_eq,GuardLinkJump.jump,up,slot,L,u]
  split_ifs <;> omega

#print axioms across
#print axioms closeness
#print axioms iffJump
end
end StripPoolCross
