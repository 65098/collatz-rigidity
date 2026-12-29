-- Lean 4.30.0-rc2. Global price on the retained sources.
import IslandPortCommon
namespace IslandPortFees
open IslandPortLines

open IslandPortCharge StripClock StripNoise PrimitiveRoots FloorUnion Classical
open WordCover GuardArmWalk GuardRunStack Filter
open IslandPortJoint (Pair)

def Thin (h k d r side y x : ℕ) :=
  (∃ t, Tight h k d r side y t x) ∧ ¬noiseK k h (x+side)

theorem endpoint {h k d r : ℕ} (a : d+8*k≤h) (p : 0<k)
    (v : r≤d+k) (side y N : ℕ) :
    tally (Thin h k d r side y) N ≤ IslandPortLines.price (d+k) r * span h := by
  · obtain ⟨A,g⟩ := window h (d+k)
    have z : tally (fun _ => True) (span h) ≤ span h := by
      apply cover _ (fun j i => i=j)
      · exact fun i u _ => ⟨i,u,rfl⟩
      intro j _ i _ l _ e f;omega
    apply le_trans _ (Nat.mul_le_mul_left (IslandPortLines.price (d+k) r) z)
    apply sumCover _ _ (fun j x => Tight h k d r side y (A+j) x)
    · rintro x _ ⟨⟨t,c⟩,q⟩
      have s := g t (place p c.1.2.1 q (by omega) c.1.2.2.1)
      exact ⟨t-A,by omega,trivial,by rwa [Nat.add_sub_of_le s.1]⟩
    exact fun j _ _ => tight v side y _ N
noncomputable def fee (h k d r side x : ℕ) (w : ℕ → ℝ) (Y : Finset ℕ) :=
  ∑ y ∈ Y, if Thin h k d r side y x then w y else 0

theorem cost {h k d r : ℕ} (a : d+8*k≤h) (p : 0<k)
    (v : r≤d+k) (side N : ℕ) (w : ℕ → ℝ) (q : ∀ i, 0≤w i) (Y : Finset ℕ) :
    (∑ x ∈ Finset.range N, fee h k d r side x w Y) ≤
      (IslandPortLines.price (d+k) r:ℝ)*(span h:ℝ)*∑ y ∈ Y, w y := by
  unfold fee
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro y _
  have c : (tally (Thin h k d r side y) N:ℝ)≤(IslandPortLines.price (d+k) r:ℝ)*(span h:ℝ) := by
    exact_mod_cast endpoint a p v side y N
  apply le_trans _ (mul_le_mul_of_nonneg_right c (q y))
  rw [asSum,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro x _
  simp [bit]

open IslandPortCommon IslandPortAverage IslandPortMean
theorem both {h k d r x y z i j : ℕ}
    (e : Cell h k d r 0 y i x) (f : Cell h k d r 1 z j x)
    (l : ¬noiseK k h x) (u : ¬noiseK k h (x+1)) (m : ¬Wide x (d+k)) :
    Thin h k d r 0 y x ∧ Thin h k d r 1 z x := by
  have q : Good x (d+k) i j := by
    by_contra w
    exact m ⟨i,j,e.2.2.1,f.2.2.1,w⟩
  unfold Good at q
  refine ⟨⟨⟨i,e,?_⟩,l⟩,⟨⟨j,f,?_⟩,u⟩⟩
  · rw [Nat.add_zero];linarith [IslandPortAverage.pos (x+1) (d+k) j]
  linarith [IslandPortAverage.pos x (d+k) i]
#print axioms both
#print axioms cost
end IslandPortFees
