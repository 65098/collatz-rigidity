-- Lean 4.30.0-rc2. A height-only obstruction. Does not assert existence of an Ok table.
import IslandPortRatioObstruction
namespace IslandPortRatioBlind
open IslandPortRatioTicks IslandPortRatioHalve IslandPortRatioWindows
open GuardDualTable GuardLinkFan StripGateClock ForestGateUniversal Finset Classical
noncomputable section
variable {n : ℕ} {P : ℕ → Port n} {V : Finset ℕ} {K H v w : ℕ}
theorem logBound (a : 2^128≤n) : width n≤n/4 := by
  have low : n≠0 := by omega
  have b := (Nat.le_log2 low).mpr a
  have u (m : ℕ) (q : 128≤m) : 100*m≤2^m := by
    induction q with
    | refl => decide
    | @step r d ih => change 128≤r at d;rw [pow_succ];omega
  have y := (u _ b).trans (Nat.log2_self_le low)
  have e : n+2≤2^(n.log2+2) := by
    have p := Nat.lt_log2_self (n:=n)
    rw [show n.log2+2=n.log2+1+1 by omega,pow_succ]
    omega
  have m : 6*(n+2)^6 < 2^(3+(n.log2+2)*6) := by
    rw [pow_add,pow_mul]
    have z := Nat.pow_le_pow_left e 6
    have r : 0<(n+2)^6 := by positivity
    omega
  have h := (Nat.log2_lt (by positivity : 6*(n+2)^6≠0)).mpr m
  unfold width gap;omega

theorem sparse (x : v∈V) (y : w∈V) (z : v≠w)
    (s : ∀ c, ((P v).D (P v).i).h c≤K ∨ H≤((P v).D (P v).i).h c) :
    (ticks P V K H).card≤width n := by
  have t : ticks P V K H ⊆ Ico K (K+width n) := by
    intro i p
    obtain ⟨e,q,g⟩ := test.mp p
    obtain ⟨j,r,l⟩ := mem_biUnion.mp (g v x w y z)
    obtain ⟨c,_,rfl⟩ := mem_image.mp (mem_filter.mp r).1
    obtain ⟨m,h⟩ := mem_Ico.mp l
    have := s c
    exact mem_Ico.mpr ⟨e,by omega⟩
  simpa using card_le_card t

theorem exampleHeights (a : 2^128≤n) :
    ∃ (f : Fin (n+1) → ℕ) (k r j : Fin (n+1)), Function.Injective f ∧
      (∀ c, InBlock (f c) n) ∧ n/2≤f r-f k ∧ n/2≤f j-f r ∧
      (∀ c, f c≤f k ∨ f r≤f c) := by
  let B := (n+1)^6+1
  let f := fun c : Fin (n+1) => if c.val=0 then B else B+n+c.val
  refine ⟨f,⟨0,by omega⟩,⟨1,by omega⟩,⟨n,by omega⟩,?_,?_,?_,?_,?_⟩
  · intro v w e
    apply Fin.ext
    unfold f at e;split_ifs at e <;> omega
  · have r : B+n+n≤(n+2)^6 := by unfold B;nlinarith [Nat.zero_le (n^5),Nat.zero_le (n^4),Nat.zero_le (n^3)]
    intro c;unfold InBlock f;change B≤_ ∧ _;split_ifs <;> omega
  · simp [f];omega
  · simp [f,show n≠0 by omega];omega
  · intro c;change (if c.val=0 then B else B+n+c.val)≤B ∨ B+n+1≤(if c.val=0 then B else B+n+c.val);split <;> omega
#print axioms exampleHeights
#print axioms sparse
#print axioms logBound
end
end IslandPortRatioBlind
