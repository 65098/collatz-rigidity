-- Lean 4.30.0-rc2. Cold positions require a large denominator, even outside the clock box.
import GuardLinkQuietDen
namespace GuardLinkQuietCold
open GuardLinkJump GuardLinkJumpSafe GuardLinkPoolPhase GuardLinkJumpNetwork
open GuardLinkJumpBox ForestPoolPairs ForestHiddenPrefix StripPoolSample StripPoolBlind
open GuardLinkQuietOrder GuardLinkJumpChain GuardLinkJumpExtreme GuardLinkQuietSqueeze
open IslandPortRatioPalette IslandPortRatioPoolWord GuardLinkQuietDen GuardLinkQuietGrid
open GuardLinkQuietActive Finset Classical StripTriStamp
noncomputable section
variable {n : ℕ} {f : ℕ → Sample n} {r : ℕ → ℕ → ℕ} {E W A B : Finset ℕ} {a m X Y : ℕ}
    {i j : Arm n}
theorem cold (p : ∀ m∈E,real (F f m)) (g : RowsAt f X E (r X)) (h : RowsAt f Y E (r Y))
    (k : ∀ m∈E,∀ q∈E,key (F f m)=key (F f q)) (A : a∈E)
    (H : active f r E i X Y) (J : ¬active f r E j X Y) :
    (less f r a j X Y ∧ L f r a i j Y<L f r a i j X) ∨
    (¬less f r a j X Y ∧ L f r a i j X<L f r a i j Y) := by
  have sig (m) (M : m∈E) (z : Arm n) :
      less f r m z X Y ↔ (data f r X Y a z).A * gapAt f r X Y m <
        (data f r X Y a z).M*(data f r X Y a z).Y := by
    have eq : data f r X Y m z=data f r X Y a z :=
      pinned (k m M a A) (g.2 m M a A z.1 z.2) (h.2 m M a A z.1 z.2)
    rw [←eq]; exact sign (p m M) M g h
  have stable (m) (M : m∈E) : less f r a j X Y ↔ less f r m j X Y :=
    (ForestQuietTransfer.iffOrder p g h A M j.1 j.2).mp (fun c => J ⟨a,A,m,M,c⟩)
  obtain ⟨m,M,q,Q,t⟩ := H
  have ne : ¬(less f r m i X Y ↔ less f r q i X Y) :=
    fun e => (ForestQuietTransfer.iffOrder p g h M Q i.1 i.2).mpr e t
  have e := delta (f:=f) (r:=r) (a:=a) (i:=i) (j:=j) (X:=X) (Y:=Y)
  by_cases u : less f r a j X Y
  · refine Or.inl ⟨u,?_⟩
    by_contra! b
    have all0 (z) (Z : z∈E) : less f r z i X Y :=
      (sig z Z i).mpr (ForestQuietThreshold.push (rat (F f a) (r X a) (r Y a) j i)
        (positive _ _ _) (positive _ _ _) (by change den _ _ _*(data f r X Y a j).Y ≤ den _ _ _*(data f r X Y a i).Y;omega) _ ((sig z Z j).mp ((stable z Z).mp u)))
    exact ne (iff_of_true (all0 m M) (all0 q Q))
  refine Or.inr ⟨u,?_⟩
  by_contra! b
  have none0 (z) (Z : z∈E) : ¬less f r z i X Y := fun H0 =>
    u ((stable z Z).mpr ((sig z Z j).mpr (ForestQuietThreshold.push (rat (F f a) (r X a) (r Y a) i j)
      (positive _ _ _) (positive _ _ _) (by change den _ _ _*(data f r X Y a i).Y ≤ den _ _ _*(data f r X Y a j).Y;omega) _ ((sig z Z i).mp H0))))
  exact ne (iff_of_false (none0 m M) (none0 q Q))

theorem spread (p : ∀ m∈E,real (F f m)) (g : RowsAt f X E (r X)) (h : RowsAt f Y E (r Y))
    (k : ∀ m∈E,∀ q∈E,key (F f m)=key (F f q)) (A : a∈E)
    (H : active f r E i X Y) (l : den (F f a) i j ≤ radix n) : active f r E j X Y := by
  by_contra J
  have ne : L f r a i j X≠L f r a i j Y := by
    rcases cold p g h k A H J with t|t
    · exact t.2.ne'
    exact t.2.ne
  exact (small p g h k A H j).not_ge (l.trans (ForestJumpSize.price
    (by exact_mod_cast (show 0<radix n from Nat.two_pow_pos _)) (sub_ne_zero.mpr ne)
    (GuardLinkQuietDen.dvd (p a A) g h A)))
#print axioms spread
end
end GuardLinkQuietCold
