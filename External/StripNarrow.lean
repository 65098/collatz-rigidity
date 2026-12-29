-- Lean 4.30.0-rc2. Joint ledger with one price per endpoint, using StripClock.
import IslandPortJoint
import StripClock
namespace StripNarrow
open IslandPortCharge StripClock StripNoise PrimitiveRoots FloorUnion Classical
open WordCover GuardArmWalk GuardRunStack Filter
open IslandPortJoint (Pair)

def Thin (h k d r side y x : ℕ) :=
  End h k d r side y x ∧ ¬noiseK k h (x+side)

theorem endpoint {h k d r : ℕ} (a : d+8*k≤h) (p : 0<k) (b : 6*h≤2^k)
    (v : r≤d+k) (side y N : ℕ) :
    tally (Thin h k d r side y) N ≤ budget k d r * span h := by
  · obtain ⟨A,g⟩ := window h (d+k)
    have z : tally (fun _ => True) (span h) ≤ span h := by
      apply cover _ (fun j i => i=j)
      · exact fun i u _ => ⟨i,u,rfl⟩
      intro j _ i _ l _ e f;omega
    apply le_trans _ (Nat.mul_le_mul_left (budget k d r) z)
    apply sumCover _ _ (fun j x => Cell h k d r side y (A+j) x)
    · rintro x _ ⟨⟨t,u,c⟩,q⟩
      have s := g t (place p c.2.1 q (by omega) c.2.2.1)
      exact ⟨t-A,by omega,trivial,by rwa [Nat.add_sub_of_le s.1]⟩
    exact fun j _ _ => cell (by omega) p b v side y _ N
noncomputable def fee (h k d r side x : ℕ) (w : ℕ → ℝ) (Y : Finset ℕ) :=
  ∑ y ∈ Y, if Thin h k d r side y x then w y else 0

theorem cost {h k d r : ℕ} (a : d+8*k≤h) (p : 0<k) (b : 6*h≤2^k)
    (v : r≤d+k) (side N : ℕ) (w : ℕ → ℝ) (q : ∀ i, 0≤w i) (Y : Finset ℕ) :
    (∑ x ∈ Finset.range N, fee h k d r side x w Y) ≤
      (budget k d r:ℝ)*(span h:ℝ)*∑ y ∈ Y, w y := by
  unfold fee
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro y _
  have c : (tally (Thin h k d r side y) N:ℝ)≤(budget k d r:ℝ)*(span h:ℝ) := by
    exact_mod_cast endpoint a p b v side y N
  apply le_trans _ (mul_le_mul_of_nonneg_right c (q y))
  rw [asSum,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro x _
  simp [bit]

theorem charge {h k d r side x y : ℕ} {w : ℕ → ℝ} {Y : Finset ℕ}
    (q : ∀ i, 0≤w i) (e : Thin h k d r side y x) (m : 0<w y → y∈Y) :
    w y≤fee h k d r side x w Y := by
  unfold fee
  by_cases f : 0<w y
  · apply le_trans _ (Finset.single_le_sum (f:=fun z => if Thin h k d r side z x then w z else 0)
      (fun _ _ => by dsimp only;split <;> simp [q]) (m f))
    simp [e]
  exact le_trans (not_lt.mp f) (Finset.sum_nonneg fun _ _ => by split <;> simp [q])

theorem weighted {h k d r : ℕ} (a : d+8*k≤h) (p : 0<k) (b : 6*h≤2^k)
    (v : r≤d+k) (N : ℕ) (P : ℕ → Prop)
    (w u : ℕ → ℝ) (q : ∀ i, 0≤w i) (s : ∀ i, 0≤u i) (Y Z : Finset ℕ)
    (cov : ∀ x<N, P x → ¬noiseK k h x ∧ ¬noiseK k h (x+1) ∧ ∃ y z, Pair h k d r x y z ∧
      (0<w y → y∈Y) ∧ (0<u z → z∈Z) ∧ 1≤w y+u z) :
    (tally P N:ℝ) ≤ (budget k d r:ℝ)*(span h:ℝ)*
      ((∑ y ∈ Y, w y)+(∑ z ∈ Z, u z)) := by
  rw [mul_add,asSum]
  apply le_trans _ (add_le_add (cost a p b v 0 N w q Y) (cost a p b v 1 N u s Z))
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x l
  by_cases g : P x
  · obtain ⟨b1,b2,y,z,⟨e,f,_⟩,m,n,t⟩ := cov x (Finset.mem_range.mp l) g
    rw [bit,if_pos g,Nat.cast_one]
    exact t.trans (add_le_add (charge q ⟨e,b1⟩ m) (charge s ⟨f,b2⟩ n))
  rw [bit,if_neg g,Nat.cast_zero]
  unfold fee
  exact add_nonneg (Finset.sum_nonneg fun _ _ => by split <;> simp [q])
    (Finset.sum_nonneg fun _ _ => by split <;> simp [s])

#print axioms endpoint
#print axioms weighted
end StripNarrow
