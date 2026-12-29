-- Lean 4.30.0-rc2. Each pair can choose its own clocks and its own height in a band.
import IslandPortRatioPairPack
namespace IslandPortRatioBand
open IslandPortRatioRelay IslandPortRatioChain IslandPortRatioLevels IslandPortRatioSavings
open IslandPortRatioHalve GuardDualTable GuardLinkFan StripGateClock StripTriStamp Finset Classical
noncomputable section
variable {n : ℕ} {P : ℕ → Port n} {V : Finset ℕ} {K H h G w : ℕ}
def Band (P : ℕ → Port n) (V : Finset ℕ) (h w : ℕ) :=
  ∀ v∈V,∀ u∈V,v≠u → ∃ j, h≤j ∧ j≤h+w ∧ Nonempty (Link (P v) (P u) j)
theorem extend {b : ℕ} (m : b≤H) (s : Route P V K b G) : Route P V K H G := by
  induction m with
  | refl => exact s
  | step _ ih => exact .pay ih
theorem small {j : ℕ} (a : 2^128≤n) (s : h≤j) : fits n (h+gain n (H-h)) j := by
  have e : 2^2≤6*(n+2)^6 := by
    have q : 0<(n+2)^6 := by positivity
    omega
  have m : 3≤gap ((n+2)^6) := by
    have := (Nat.le_log2 (by omega : 6*(n+2)^6≠0)).mpr e
    unfold gap;omega
  let d := h+gain n (H-h)-j
  have l : d+5≤gap ((n+2)^6)+2 := by unfold d gain;omega
  apply lt_of_lt_of_le _ (Nat.pow_le_pow_right (by decide : 0<2) l)
  change 16*2^d+2<2^(d+5)
  rw [pow_add];have := Nat.two_pow_pos d;omega
theorem add (a : 2^128≤n) (u : h+w≤H) (b : Band P V h w)
    (s : Route P V K (h+w) G) :
    Route P V K H (gain n (H-h)-w+G) := by
  by_cases e : gain n (H-h)≤w
  · rw [Nat.sub_eq_zero_of_le e,zero_add]
    exact extend u s
  have r : h+gain n (H-h)≤H := by unfold gain;omega
  rw [show gain n (H-h)-w=h+gain n (H-h)-(h+w) by omega]
  apply extend r
  apply Route.skip (by omega) _ s
  intro v i x t j
  obtain ⟨c,l,p,y⟩ := b v i x t j
  exact ⟨c,p,small (H:=H) a l,y⟩
theorem start {F : Data n} {j r k : Fin (n+1)} {L R : Finset ℕ} {z : ℕ}
    (a : 2^128≤n) (l : F.h k≤H)
    (g : ∀ v∈V, Chosen F j r k L R z v (P v)) :
    Route P V (F.h k) H (gain n (H-F.h k)) := by
  have b : Band P V (F.h k) 0 :=
    fun v t u s _ => ⟨_,le_rfl,le_rfl,⟨bottom (g v t) (g u s)⟩⟩
  exact add a l b Route.stop
#print axioms add
#print axioms start
end
end IslandPortRatioBand
