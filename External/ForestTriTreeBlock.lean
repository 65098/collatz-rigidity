import ForestTriTreeTail

namespace ForestTriBlock
open ForestTriTreeWeight ForestTriTreeSum ForestTriTreePrice ForestGateFamily ForestOddTight Finset IslandPortRatioFutureScale

theorem window {n : ℕ} (h : 2^128≤n) {W : Finset ℕ} {x : ℕ}
    (L : loss W (depth n) x<400*height n/1000000) :
    ∃ j,0<j ∧ j+490≤height n/5 ∧ ∀ d<490,full W (j+d) x := by
  by_contra! H
  let m := 400*height n/1000000
  have size := (scale h).1
  unfold E at size
  have r : 1+490*m≤height n/5 := by unfold m;omega
  have a : height n/5≤depth n := by
    have z := (ForestTriTreePrice.bounds n).2.2
    unfold gate IslandPortRatioRelayTop.top at z
    omega
  have bad (i : ℕ) : ∃ d, i<m → d<490 ∧ ¬full W (1+490*i+d) x := by
    by_cases l : i<m
    · obtain ⟨d,D,F⟩ := H (1+490*i) (by omega) (by omega)
      exact ⟨d,fun _ => ⟨D,F⟩⟩
    exact ⟨0,fun b => (l b).elim⟩
  choose f F using bad
  apply L.not_ge
  unfold loss
  change m≤_
  rw [←card_range m]
  apply card_le_card_of_injOn (fun i => 1+490*i+f i)
  · intro i I
    have b := mem_range.mp I
    obtain ⟨c,d⟩ := F i b
    exact mem_filter.mpr ⟨mem_range.mpr (by dsimp;omega),d⟩
  intro i I j J eq
  dsimp at eq
  have A := (F i (mem_range.mp I)).1
  have B := (F j (mem_range.mp J)).1
  omega

theorem block {n : ℕ} {V : Finset ℕ} {f : ℕ→ℕ} (h : 2^128≤n)
    (B : 2^(gate n-183*height n/1000000)<V.card) (I : Set.InjOn f V)
    (H : ∀ q∈V,f q<2^gate n) :
    ∃ j,0<j ∧ j+490≤height n/5 ∧ ∃ U⊆V,2^(gate n-185*height n/1000000)<U.card ∧
      ∀ q∈U,∀ r<490,full (V.image f) (j+r) (f q) := by
  let A := V.filter fun q => 400*height n/1000000≤loss (V.image f) (depth n) (f q)
  let S := V \ A
  obtain ⟨c,b,_⟩ := scale h
  have e : 8≤E n := by unfold E;omega
  have small : A.card≤2^(gate n-184*height n/1000000) := by
    have im : ∀ y∈V.image f,y<2^gate n := by
      intro y T
      obtain ⟨q,Q,rfl⟩ := mem_image.mp T
      exact H q Q
    apply le_trans _ (ForestTriTreeTail.tail h im)
    apply card_le_card_of_injOn f
    · intro q Q
      obtain ⟨w,z⟩ := mem_filter.mp Q
      exact mem_filter.mpr ⟨mem_image_of_mem _ w,z⟩
    exact fun _ P _ Q => I (mem_filter.mp P).1 (mem_filter.mp Q).1
  have big : 2^(gate n-184*height n/1000000)<S.card := by
    have d : gate n-184*height n/1000000+1≤gate n-183*height n/1000000 := by
      unfold gate IslandPortRatioRelayTop.top;omega
    have l := (Nat.pow_le_pow_right (by decide : 0<2) d).trans_lt B
    rw [pow_succ] at l
    have := le_card_sdiff (t:=V) (s:=A)
    unfold S
    omega
  have step (q : ℕ) : ∃ j : Fin (height n/5+1),q∈S → 0<j.val ∧ j.val+490≤height n/5 ∧
      ∀ d<490,full (V.image f) (j.val+d) (f q) := by
    by_cases a : q∈S
    · obtain ⟨p,z⟩ := mem_sdiff.mp a
      obtain ⟨j,J,L,M⟩ := window h (W:=V.image f) (x:=f q)
        (lt_of_not_ge fun g => z (mem_filter.mpr ⟨p,g⟩))
      exact ⟨⟨j,by omega⟩,fun _=>⟨J,L,M⟩⟩
    exact ⟨0,fun w => (a w).elim⟩
  choose F G using step
  have fee : Fintype.card (Fin (height n/5+1))*2^(gate n-185*height n/1000000)<S.card := by
    rw [Fintype.card_fin]
    apply lt_of_le_of_lt _ big
    apply (Nat.mul_le_mul_right _ (show height n/5+1≤2^E n by omega)).trans
    rw [←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold gate IslandPortRatioRelayTop.top;omega)
  obtain ⟨U,P,D,J⟩ := IslandPortRatioFutureSync.pigeon F fee
  obtain ⟨x,X⟩ := card_pos.mp ((Nat.two_pow_pos _).trans D)
  refine ⟨(F x).val,(G x (P X)).1,(G x (P X)).2.1,U,P.trans sdiff_subset,D,?_⟩
  intro q Q
  rw [J x X q Q]
  exact (G q (P Q)).2.2

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestTriBlock.window, #[`ForestOddTight.scale,`ForestTriTreePrice.bounds,`Finset.card_le_card_of_injOn]),
      (`ForestTriBlock.block, #[`ForestTriBlock.window,`ForestTriTreeTail.tail,`IslandPortRatioFutureSync.pigeon])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext,`Quot.sound,`Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestTriBlock
