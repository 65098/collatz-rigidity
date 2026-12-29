-- Lean 4.30.0-rc2. One common reference slot, independent of the two compared tables.
import ForestJumpUniform
namespace GuardLinkJumpChain
open ForestGateFamily ForestPoolPairs ForestHiddenPrefix StripPoolSample StripPoolBlind
open GuardLinkJumpSafe GuardLinkJumpBatch GuardLinkJump ForestJointSafe GuardLinkPoolPhase
open IslandPortRatioPalette IslandPortRatioRelay StripNearTest StripPoolAfter
open GuardDualSlope IslandPortRatioPoolWord Finset Classical StripTriStamp ForestJumpColumns
noncomputable section
variable {n : ℕ} {P Q : Pair n}
def proj (s : Slot) (z : ℤ) := s.A*z/s.M
theorem mono (s : Slot) : Monotone (proj s) :=
  fun _ _ h => Int.ediv_le_ediv s.hm (mul_le_mul_of_nonneg_left h s.ha.le)
theorem pinned (k : key P=key Q) {x y X Y} {j : Col n} {b : Bool}
    (h : value P j b x=value Q j b X) (g : value P j b y=value Q j b Y) :
    slot P x y j b=slot Q X Y j b := by
  have K : tag (row P) j=tag (row Q) j := congrArg (fun c : Key n => (c.2 j).2) k
  have A : a P j b=a Q j b := by
    cases b
    · exact congrArg (fun v : Tag => 3^v.1.1.2) K
    exact congrArg (fun v : Tag => 3^v.1.2.2) K
  have M : m P j b=m Q j b := by
    cases b
    · exact congrArg (fun v : Tag => 2^v.1.1.1) K
    exact congrArg (fun v : Tag => 2^v.1.2.1) K
  simp only [slot,A,M,h,g]
theorem wide (a : 2^128≤n) (p : real P) {d : ℕ} (D : height n/20000≤d) :
    ∃ C : Finset (Col n), n/2^100<C.card ∧
    ∀ j∈C,∀ l∈C,∀ b : Bool,∀ x y : ℕ,
      ∃ u v : ℤ,0<u ∧ 0<v ∧ ratio (slot P x y j b) (slot P x y l b) u v ∧
        min u v ≤ (2:ℤ)^d*(radix n:ℤ) := by
  obtain ⟨W,w,h⟩ := ForestJumpBins.bins a (stamp P) (bounded p)
  refine ⟨W,w,?_⟩
  intro j r l t b x y
  have m := h j r l t
  have q := h l t j r
  obtain ⟨u,v,U,V,e,g⟩ := ForestJumpRatio.small (d:=height n/20000) P x y j l b
    (by cases b; exact m 0; exact m 1) (by cases b; exact q 0; exact q 1)
    (by cases b; exact m 2; exact m 3) (by cases b; exact q 2; exact q 3)
  exact ⟨u,v,U,V,e,g.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by decide : (1:ℤ)≤2) D) (Int.natCast_nonneg _))⟩

theorem inside {f : ℤ → ℤ} (m : Monotone f) {a b x y : ℤ}
    (l : a≤x) (r : x≤b) (u : a≤y) (v : y≤b) (h : f x≠f y) : f a≠f b := by
  intro e
  exact h ((le_antisymm ((m r).trans_eq e.symm) (m l)).trans
    (le_antisymm ((m v).trans_eq e.symm) (m u)).symm)
#print axioms wide
end
end GuardLinkJumpChain
