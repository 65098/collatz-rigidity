-- Lean 4.30.0-rc2. Three ordered classes suffice for both arms together.
import GuardLinkJumpExtreme
namespace GuardLinkJumpCuts
open ForestGateFamily ForestPoolPairs ForestHiddenPrefix StripPoolSample StripPoolBlind
open GuardLinkJumpSafe GuardLinkJumpBatch GuardLinkJump ForestJointSafe GuardLinkPoolPhase
open IslandPortRatioPalette IslandPortRatioRelay StripNearTest StripPoolAfter
open GuardDualSlope IslandPortRatioPoolWord Finset Classical StripTriStamp GuardLinkJumpChain
open GuardLinkJumpExtreme GuardLinkPoolOrder
noncomputable section
variable {n : ℕ} {f : ℕ → Sample n} {r : ℕ → ℕ → ℕ} {E : Finset ℕ}
    {x y s t : ℕ} {C : Finset (Col n)}
def changed (f : ℕ → Sample n) (r : ℕ → ℕ → ℕ) (x y s i : ℕ) (C : Finset (Col n)) (b : Bool) :=
  ∃ j∈C,jumps f r x y s i j b
def rank (f : ℕ → Sample n) (r : ℕ → ℕ → ℕ) (x y s i : ℕ) (C : Finset (Col n)) :=
  (if changed f r x y s i C false then 1 else 0 : ℕ) +
  (if changed f r x y s i C true then 1 else 0 : ℕ)
theorem cuts
    (p : ∀ i∈E, real (F f i)) (k : ∀ i∈E,∀ j∈E,key (F f i)=key (F f j))
    (X : RowsAt f x E (r x)) (Y : RowsAt f y E (r y)) (S : s∈E)
    (u : ∀ i∈E,gapAt f r x y s≤gapAt f r x y i ∧ gapAt f r x y i≤gapAt f r x y t)
    (e : ∀ i∈E,∀ q∈E,∀ b : Bool,∀ j∈C,jumps f r x y i q j b →
          ∀ l∈C,(jumps f r x y i q l b ↔ jumps f r x y s t l b))
    {i q : ℕ} (I : i∈E) (Q : q∈E) (w : gapAt f r x y i≤gapAt f r x y q) :
    let a := rank f r x y s i C
    let b := rank f r x y s q C
    a≤b ∧ b≤2 ∧ (a=b ↔ ∀ j∈C,∀ c,¬jumps f r x y i q j c) := by
  have side (b : Bool) :
      (changed f r x y s i C b → changed f r x y s q C b) ∧
      ((changed f r x y s i C b ↔ changed f r x y s q C b) ↔
        ∀ j∈C,¬jumps f r x y i q j b) := by
    let z := gapAt f r x y
    let A := fun m j => slot (F f m) (r x m) (r y m) j b
    let val := fun m j => proj (A m j) (z m)
    have keyEq (m) (N : m∈E) (j : Col n) : A m j=A s j :=
      pinned (k m N s S) (X.2 m N s S j b) (Y.2 m N s S j b)
    have order0 (j : Col n) : val s j≤val i j ∧ val i j≤val q j := by
      unfold val
      rw [keyEq i I,keyEq q Q]
      exact ⟨mono _ (u i I).1,mono _ w⟩
    have two (m) (N : m∈E) (j : Col n) :
        val m j=(A s j).Y ∨ val m j=(A s j).Y-1 := by
      rw [←keyEq m N j]
      have eq : val m j=disp (F f m) j b (r x m) (r y m)/(GuardLinkPoolPhase.m (F f m) j b:ℤ) := rfl
      rw [eq]
      rw [rounded (p m N) (X.1 m N).1 (Y.1 m N).1 j b]
      split <;> simp [A,slot]
    constructor
    · rintro ⟨j,J,H⟩
      change val s j≠val i j at H
      exact ⟨j,J,((lt_of_le_of_ne (order0 j).1 H).trans_le (order0 j).2).ne⟩
    constructor
    · intro a j J H
      change val i j≠val q j at H
      have sj : val s j≠val q j := ((order0 j).1.trans_lt (lt_of_le_of_ne (order0 j).2 H)).ne
      obtain ⟨l,L,B⟩ := a.mpr ⟨j,J,sj⟩
      have g : val s j≠val i j := (e s S i I b l L B j J).mpr ((e s S q Q b j J sj j J).mp sj)
      have := two s S j
      have := two i I j
      have := two q Q j
      omega
    · intro a
      constructor
      · rintro ⟨j,J,H⟩
        have t0 : val i j=val q j := not_ne_iff.mp (a j J)
        exact ⟨j,J,fun eq => H (Eq.trans eq t0.symm)⟩
      rintro ⟨j,J,H⟩
      have t0 : val i j=val q j := not_ne_iff.mp (a j J)
      exact ⟨j,J,fun eq => H (Eq.trans eq t0)⟩
  have form : (∀ j∈C,∀ c,¬jumps f r x y i q j c) ↔
      (∀ j∈C,¬jumps f r x y i q j false) ∧ (∀ j∈C,¬jumps f r x y i q j true) := by
    exact ⟨fun a => ⟨fun j J => a j J false,fun j J => a j J true⟩,
      fun a j J b => by cases b;exact a.1 j J;exact a.2 j J⟩
  dsimp only [rank]
  rw [form,←(side false).2,←(side true).2]
  have := (side false).1
  have := (side true).1
  split_ifs <;> simp_all
#print axioms cuts
end
end GuardLinkJumpCuts
