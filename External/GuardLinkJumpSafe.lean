-- Lean 4.30.0-rc2. Requires ForestJointSafe from the external bridge.
import GuardLinkJump
import ForestJointSafe
import GuardLinkPoolOrder
namespace GuardLinkJumpSafe
open ForestPoolPairs ForestHiddenPrefix StripPoolSample StripPoolBlind
open GuardLinkPoolPhase GuardLinkPoolOrder GuardLinkWordTight GuardLinkWordBand GuardLinkJump
open IslandPortRatioPoolWord IslandPortRatioPoolMatch IslandPortRatioPalette IslandPortRatioRelay
open GuardDualSlope StripTriStamp Finset Classical
noncomputable section
variable {n : ℕ} {P Q : Pair n} {x y X Y : ℕ}
def diff (P : Pair n) (x y : ℕ) := (baseX P x:ℤ)-baseX P y
def slot (P : Pair n) (x y : ℕ) (j : Col n) (b : Bool) : Slot where
  A := a P j b
  M := m P j b
  Y := (value P j b x:ℤ)-value P j b y
  ha := by exact_mod_cast (show 0<a P j b by unfold a mult;split <;> positivity)
  hm := by exact_mod_cast pos P j b
def changeAt (P Q : Pair n) (x y X Y : ℕ) (j : Col n) (b : Bool) :=
  disp P j b x y/(m P j b:ℤ) ≠ disp Q j b X Y/(m Q j b:ℤ)
theorem spec (p : real P) (q : real Q) (k : key P=key Q)
    (s : x∈rows P) (t : y∈rows P) (S : X∈rows Q) (T : Y∈rows Q)
    {j : Col n} {b : Bool} (h : value P j b x=value Q j b X)
    (g : value P j b y=value Q j b Y) {d : ℕ}
    (c : (2:ℤ)^d*|err P Q j b x X-err P Q j b y Y| < m P j b) :
    tight (slot P x y j b) (diff P x y) (diff Q X Y) (2^d) (radix n) ∧
    (changeAt P Q x y X Y j b ↔ jump (slot P x y j b) (diff P x y) (diff Q X Y)) := by
  have K : tag (row P) j=tag (row Q) j := congrArg (fun c : Key n => (c.2 j).2) k
  have A : a P j b=a Q j b := by
    cases b
    · exact congrArg (fun v : Tag => 3^v.1.1.2) K
    exact congrArg (fun v : Tag => 3^v.1.2.2) K
  have M : m P j b=m Q j b := by
    cases b
    · exact congrArg (fun v : Tag => 2^v.1.1.1) K
    exact congrArg (fun v : Tag => 2^v.1.2.1) K
  refine ⟨⟨?_,?_⟩,?_⟩
  · rw [line p q k s t S T h g] at c
    have e : diff P x y-diff Q X Y=delta P Q x X-delta P Q y Y := by unfold delta diff;ring
    rw [e]
    exact c
  · have H := congrArg Prod.snd ((info p t j).2.trans (info p s j).2.symm)
    have w : Nat.ModEq (radix n) (value P j b y) (value P j b x) := by
      cases b
      · exact congrArg (fun v : Tag => v.2.2.1) H
      exact congrArg (fun v : Tag => v.2.2.2) H
    exact Nat.modEq_iff_dvd.mp w
  unfold changeAt
  rw [rounded p s t,rounded q S T,←h,←g]
  have L := GuardLinkPoolPhase.identity p s t j b
  have R := GuardLinkPoolPhase.identity q S T j b
  unfold disp at L R
  rw [←A,←M,←h,←g] at R
  simp only [order,decide_eq_true_eq,GuardLinkJump.jump,up,slot,diff,L,R]
  split_ifs <;> omega
#print axioms spec
end
end GuardLinkJumpSafe
