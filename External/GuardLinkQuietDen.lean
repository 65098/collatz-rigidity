-- Lean 4.30.0-rc2. Reduced coefficients at arbitrary clock separation.
import GuardLinkQuietSqueeze
namespace GuardLinkQuietDen
open GuardLinkJump GuardLinkJumpSafe GuardLinkPoolPhase GuardLinkJumpNetwork
open GuardLinkJumpBox ForestPoolPairs ForestHiddenPrefix StripPoolSample StripPoolBlind
open GuardLinkQuietOrder GuardLinkJumpChain GuardLinkJumpExtreme GuardLinkQuietSqueeze
open IslandPortRatioPalette IslandPortRatioPoolWord StripTriStamp
noncomputable section
variable {n : ℕ} {f : ℕ → Sample n} {r : ℕ → ℕ → ℕ} {E : Finset ℕ} {a m X Y : ℕ}
    {i j : Arm n}
def den (P : Pair n) (i j : Arm n) :=
  (3:ℤ)^(oddN P i-oddN P j)*2^(timeN P j-timeN P i)
def L (f : ℕ → Sample n) (r : ℕ → ℕ → ℕ) (a : ℕ) (i j : Arm n) (x : ℕ) :=
  den (F f a) i j * V f r a j x - den (F f a) j i * V f r a i x
theorem positive (P : Pair n) (i j : Arm n) : 0<den P i j := by unfold den;positivity
theorem rat (P : Pair n) (x y : ℕ) (i j : Arm n) :
    ratio (slot P x y i.1 i.2) (slot P x y j.1 j.2) (den P j i) (den P i j) := by
  have A (t : Arm n) : (slot P x y t.1 t.2).A=(3:ℤ)^oddN P t := by
    rcases t with ⟨_,b⟩
    cases b <;> change ((3^_:ℕ):ℤ)=(3:ℤ)^_ <;> push_cast <;> rfl
  have M (t : Arm n) : (slot P x y t.1 t.2).M=(2:ℤ)^timeN P t := by
    rcases t with ⟨_,b⟩
    cases b <;> change ((2^_:ℕ):ℤ)=(2:ℤ)^_ <;> push_cast <;> rfl
  unfold ratio den
  rw [A,A,M,M,mul_right_comm _ ((2:ℤ)^_) ((3:ℤ)^_),←pow_add,mul_assoc,←pow_add,
      mul_right_comm ((3:ℤ)^_) ((2:ℤ)^_) ((3:ℤ)^_),←pow_add,mul_assoc,←pow_add]
  congr 2 <;> omega
theorem delta :
    L f r a i j X-L f r a i j Y=den (F f a) i j*(data f r X Y a j).Y-
    den (F f a) j i*(data f r X Y a i).Y := by
  unfold L GuardLinkJumpNetwork.V data slot
  dsimp only
  ring
theorem dvd (p : real (F f a)) (g : RowsAt f X E (r X)) (h : RowsAt f Y E (r Y)) (A : a∈E) :
    (radix n:ℤ) ∣ L f r a i j X-L f r a i j Y := by
  have D (u : Arm n) : (radix n:ℤ) ∣ (data f r X Y a u).Y := by
    have H := congrArg Prod.snd ((info p (h.1 a A).1 u.1).2.trans (info p (g.1 a A).1 u.1).2.symm)
    have q : Nat.ModEq (radix n) (value (F f a) u.1 u.2 (r Y a)) (value (F f a) u.1 u.2 (r X a)) := by
      rcases u with ⟨v,b⟩
      cases b
      · exact congrArg (fun v : Tag => v.2.2.1) H
      exact congrArg (fun v : Tag => v.2.2.2) H
    exact Nat.modEq_iff_dvd.mp q
  rw [delta]
  exact dvd_sub (dvd_mul_of_dvd_right (D j) _) (dvd_mul_of_dvd_right (D i) _)
theorem small (p : ∀ m∈E,real (F f m)) (g : RowsAt f X E (r X)) (h : RowsAt f Y E (r Y))
    (k : ∀ m∈E,∀ q∈E,key (F f m)=key (F f q)) (A : a∈E)
    (H : active f r E i X Y) (j : Arm n) :
    |L f r a i j X-L f r a i j Y| < den (F f a) i j := by
  rw [delta]
  exact GuardLinkQuietSqueeze.all p g h k A H (j:=j) (rat _ _ _ _ _) (positive _ _ _) (positive _ _ _)
#print axioms small
end
end GuardLinkQuietDen
