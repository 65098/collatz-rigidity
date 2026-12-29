-- Lean 4.30.0-rc2. Binning adapted from ForestJointCapacity.
import IslandPortRatioAnchorResult
import IslandPortRatioPoolSplit
open IslandPortRatioPoolMatch ForestPoolPairs IslandPortRatioPoolSplit IslandPortRatioAnnulus IslandPortRatioRelay
open IslandPortRatioPalette IslandPortRatioAnchorSelect GuardLinkFan StripTriStamp
namespace IslandPortRatioSpanCap
open ForestGateFamily ForestJointSafe StripPoolSample StripPoolBlind GuardDualSlope
open IslandPortRatioPoolWord IslandPortRatioFineJoint IslandPortRatioFinePack
open StripPreSpan StripFuzzySpan Finset Classical
noncomputable section
variable {n k d : ℕ} {f : ℕ → Sample n} {E Z T : Finset ℕ}

def width (P : Pair n) (l j : Fin (n+1)) (k : ℕ) :=
  16*2^((row P).h l+(height n-k+1)-(row P).h j)+2
theorem narrow (a : 2^128≤n) {P : Pair n} (p : real P)
    (l j : Fin (n+1)) {x y : ℕ} (s : x∈rows P) (t : y∈rows P)
    (fwd : out (atRow P x) l true ≤ out (atRow P y) l true+2^(height n-k))
    (rev : out (atRow P y) l true ≤ out (atRow P x) l true+2^(height n-k)) :
    out (atRow P x) j true ≤ out (atRow P y) j true + width P l j k := by
  have G := p.1.2.2.2.2.2.2.1 P.v p.2.2
  have A : Valid (rowPort P) x := ⟨G.1.1.1.1,G.2.1,(mem_erase.mp s).2⟩
  have B : Valid (rowPort P) y := ⟨G.1.1.1.1,G.2.1,(mem_erase.mp t).2⟩
  have D (i : Fin (n+1)) :
      dz (rowPort P) x i true-dz (rowPort P) y i true =
      (out (atRow P x) i true:ℤ)-out (atRow P y) i true :=
    sub_sub_sub_cancel_right _ _ ((row P).v i:ℤ)
  have w := IslandPortRatioAnnulus.reverse a A B (matchAt (P:=P) rfl l true)
  change _≤8*2^((row P).h l)*(|dz (rowPort P) x l true-dz (rowPort P) y l true|+2) at w
  rw [D] at w
  have c : |(out (atRow P x) l true:ℤ)-out (atRow P y) l true|+2≤4*(2:ℤ)^(height n-k) := by
    rw [show (2:ℤ)^(height n-k)=((2^(height n-k):ℕ):ℤ) by norm_cast]
    have := Nat.two_pow_pos (height n-k)
    rw [← le_sub_iff_add_le,abs_le];omega
  have u : Tight n ((row P).h l+(height n-k+1)) (dx (rowPort P) x-dx (rowPort P) y) := by
    unfold Tight;rw [pow_add,pow_succ]
    linarith only [w,mul_le_mul_of_nonneg_left c (show (0:ℤ)≤2^((row P).h l) by positivity)]
  have d := jump a A B (matchAt (P:=P) rfl j true) u
  change |dz (rowPort P) x j true-dz (rowPort P) y j true|≤_ at d
  rw [D,abs_le] at d
  unfold width
  exact_mod_cast (sub_le_iff_le_add'.mp d.2)

theorem capacity (a0 : 2^128≤n) {i : ℕ} (b : i∈E) (p : real (F f i)) (lo hi : Fin (n+1)) (h : Joint f E Z T d) (c : Complex f E T k) :
    T.card ≤ (width (F f i) lo hi k)/tol n+1 := by
  obtain ⟨r,u,_⟩ := h
  let v := fun x => out (atRow (F f i) (r x i)) hi true
  have dist (x) (hx : x∈T) (y) (hy : y∈T) (ne : x≠y) :
      ¬Around (v x) (v y) (tol n-1) ∧ v x≤v y+(width (F f i) lo hi k) := by
    have g := (u x hx).1.1 i b
    have l := (u y hy).1.1 i b
    have z := c x hx y hy ne i b i b _ g.1 _ l.1 g.2.1 l.2.1 hi true
    exact ⟨(z.1 hi true).1,narrow a0 p lo hi g.1 l.1
      (c x hx y hy ne i b i b _ g.1 _ l.1 g.2.1 l.2.1 lo true).2
      (c y hy x hx ne.symm i b i b _ l.1 _ g.1 l.2.1 g.2.1 lo true).2⟩
  by_cases e : T.Nonempty
  · obtain ⟨y,hy,minimal⟩ := exists_min_image T v e
    let bin := fun x => (v x-v y)/tol n
    have pos : 0<tol n := Nat.two_pow_pos _
    have inj : Set.InjOn bin T := by
      intro x hx z hz eq
      by_contra ne
      apply (dist x hx z hz ne).1
      have left := Nat.mod_add_div (v x-v y) (tol n)
      have right := Nat.mod_add_div (v z-v y) (tol n)
      change (v x-v y)/tol n=(v z-v y)/tol n at eq
      rw [eq] at left
      have := Nat.mod_lt (v x-v y) pos
      have := Nat.mod_lt (v z-v y) pos
      have := minimal x hx
      have := minimal z hz
      unfold Around;omega
    have sub : T.image bin ⊆ range ((width (F f i) lo hi k)/tol n+1) := by
      intro z hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      apply mem_range.mpr
      apply Nat.lt_succ_of_le
      apply Nat.div_le_div_right
      by_cases m : x=y
      · simp [m]
      have := (dist x hx y hy m).2
      exact Nat.sub_le_iff_le_add.mpr (by rw [Nat.add_comm]; assumption)
    simpa only [card_image_of_injOn inj,card_range] using card_le_card sub
  simp [not_nonempty_iff_eq_empty.mp e]

#print axioms capacity
end
end IslandPortRatioSpanCap
