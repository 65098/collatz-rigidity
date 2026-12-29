import Proofs.WordClock
import EntropyCut
import CoverBudget

namespace CollatzResearch
open Competition.WordClock CrossScale Clock24 EntropyCut WordCover HeightGain

/-- Scaled offset for any admissible chronological word, including an even cut. -/
theorem wordOffset {s b d : Nat} (w : Words s b d) :
    ∃ a : Nat, 2^d*b = 3^s*decode b w.val + a ∧
      2^s*(a+2^d) ≤ 3^s*2^d := by
  have h := RealWindow.offset (toSource w).val d
  rw [(toSource w).property.2.1, (toSource w).property.2.2] at h
  exact h

/-- A safe competitor from an odd pool is exactly a safe decoded word. -/
theorem coveredWords {S : Nat → Prop} (odd : ∀ y, S y → y%2=1) (H d x : Nat) :
    Covered S H d x ↔ ∃ w : Words (odds x d) (run x d) d,
      S (toSource w).val ∧ Safe H (toSource w).val := by
  constructor
  · rintro ⟨y,hy,⟨r,o⟩,a⟩
    let z : Sources (odds x d) (run x d) d := ⟨y, Or.inr (odd y hy), r.symm, o.symm⟩
    refine ⟨toWord z, ?_⟩
    rw [leftInverse]
    exact ⟨hy,a⟩
  · rintro ⟨w,h,a⟩
    have p := (toSource w).property.2
    exact ⟨_,h,⟨p.1.symm,p.2.symm⟩,a⟩

/-- Distinct sources at a common depth cannot reach one another. -/
theorem syncAntichain (U : Nat → Nat) {x y z : Nat}
    (free : ∀ u v, path U x u = path U x v → u=v)
    (sy : Sync U x y) (sz : Sync U x z) (d : Nat)
    {k : Nat} (pos : 0 < k) :
    path U (path U y d) k ≠ path U z d := by
  intro h
  rw [← EntropyCut.add] at h
  have := sameClock U free sy sz h
  omega

open OddCharge FoldShell CoverBudget

/-- Combine the row budget with the endpoint obstruction, without division. -/
theorem uncoveredBudget (N d a b B : Nat) (h : 2^d ≤ N) (hi : b+B ≤ 2*N)
    (q : 0 < B) (seeds : B ≤ 8*bill (fun j => bit (Early a (b+j))) B) :
    B * bill (fun i => bit (¬ Covered (fun y => b≤y ∧ y<b+B) (2*N) d (b+i))) B ≤
    B * bill (fun i => miss (2*N) (run (b+i) d)) B +
    16*(bill (fun i => failures d b B (b+i)) B + B*delayed a d b B) := by
  have p : 1 ≤ N := Nat.le_trans (Nat.pow_pos (by decide : 0 < 2)) h
  have t := Nat.mul_le_mul_left B (CoverBudget.transfer N d b B p q)
  rw [Nat.mul_add] at t
  exact Nat.le_trans t (Nat.add_le_add_left (few N d a b B h hi seeds) _)

end CollatzResearch
