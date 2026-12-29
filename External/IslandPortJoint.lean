-- Lean 4.30.0-rc2. Fractional covers of pairs, no independent-arm assumption.
import IslandPortCharge
import PortPair
namespace IslandPortJoint
open IslandRestart IslandLadder IslandPortCharge PrimitiveRoots FloorUnion CrossScale
open GateTest OrbitWindows Classical WordCover GuardArmWalk

def Pair (h k d r x y z : ℕ) :=
  End h k d r 0 y x ∧ End h k d r 1 z x ∧ Converges y ∧ ¬Converges z

theorem pair {k h d x : ℕ} (r : ℕ) (a : d+8*k≤h) (p : 0<k)
    (g : ¬Fail k h x) (f : ¬Fail k h (x+1)) (b : Boundary x) :
    ∃ y z, Pair h k d r x y z := by
  obtain ⟨t,l,m⟩ := IslandLadderPort.ceiling (d:=d+k) g p (by omega)
  obtain ⟨u,n,o⟩ := IslandLadderPort.ceiling (d:=d+k) f p (by omega)
  have q : SummitResidue.Bad r (x%2^r) := by
    apply SummitResidue.project
    intro e
    exact b.2 ((reach (x+1) r).mpr (e ▸ (reach x r).mp b.1))
  exact ⟨_,_,⟨t,l,q,g,m,rfl⟩,⟨u,n,q,f,o,rfl⟩,(reach x t).mp b.1,
    fun v => b.2 ((reach (x+1) u).mpr v)⟩

noncomputable def fee (h k d r side x : ℕ) (w : ℕ → ℝ) (Y : Finset ℕ) :=
  ∑ y ∈ Y, if End h k d r side y x then w y else 0

theorem cost {h k d r : ℕ} (a : d+7*k≤h) (p : 0<k) (b : 6*h≤2^k)
    (v : r≤d+k) (side N : ℕ) (w : ℕ → ℝ) (q : ∀ i, 0≤w i) (Y : Finset ℕ) :
    (∑ x ∈ Finset.range N, fee h k d r side x w Y) ≤
      (budget k d r:ℝ)*(6*h+1:ℝ)*∑ y ∈ Y, w y := by
  unfold fee
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro y _
  have c : (tally (End h k d r side y) N:ℝ)≤(budget k d r:ℝ)*(6*h+1:ℝ) := by
    exact_mod_cast endpoint a p b v side y N
  apply le_trans _ (mul_le_mul_of_nonneg_right c (q y))
  rw [asSum,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro x _
  simp [bit]

theorem charge {h k d r side x y : ℕ} {w : ℕ → ℝ} {Y : Finset ℕ}
    (q : ∀ i, 0≤w i) (e : End h k d r side y x) (m : 0<w y → y∈Y) :
    w y≤fee h k d r side x w Y := by
  unfold fee
  by_cases f : 0<w y
  · apply le_trans _ (Finset.single_le_sum (f:=fun z => if End h k d r side z x then w z else 0)
      (fun _ _ => by dsimp only;split <;> simp [q]) (m f))
    simp [e]
  exact le_trans (not_lt.mp f) (Finset.sum_nonneg fun _ _ => by split <;> simp [q])

theorem weighted {h k d r : ℕ} (a : d+7*k≤h) (p : 0<k) (b : 6*h≤2^k)
    (v : r≤d+k) (N : ℕ) (P : ℕ → Prop)
    (w u : ℕ → ℝ) (q : ∀ i, 0≤w i) (s : ∀ i, 0≤u i) (Y Z : Finset ℕ)
    (cov : ∀ x<N, P x → ∃ y z, Pair h k d r x y z ∧
      (0<w y → y∈Y) ∧ (0<u z → z∈Z) ∧ 1≤w y+u z) :
    (tally P N:ℝ) ≤ (budget k d r:ℝ)*(6*h+1:ℝ)*
      ((∑ y ∈ Y, w y)+(∑ z ∈ Z, u z)) := by
  rw [mul_add,asSum]
  apply le_trans _ (add_le_add (cost a p b v 0 N w q Y) (cost a p b v 1 N u s Z))
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x l
  by_cases g : P x
  · obtain ⟨y,z,⟨e,f,_⟩,m,n,t⟩ := cov x (Finset.mem_range.mp l) g
    rw [bit,if_pos g,Nat.cast_one]
    exact t.trans (add_le_add (charge q e m) (charge s f n))
  rw [bit,if_neg g,Nat.cast_zero]
  unfold fee
  exact add_nonneg (Finset.sum_nonneg fun _ _ => by split <;> simp [q])
    (Finset.sum_nonneg fun _ _ => by split <;> simp [s])
#print axioms pair
#print axioms weighted
end IslandPortJoint
