import ForestPhaseWideResult

-- Adapted from ForestWaitFar.far with an additional prefix distance constraint.
namespace ForestBandFar
open ForestGateFamily Clock24 CrossScale Finset

theorem far {n u k : ℕ} {A:Finset ℕ} (h:2^128≤n)
    (inj:Set.InjOn (fun x=>(x%2^(height n/3),run x u)) A)
    (K:height n/10≤k) (O:∀ x∈A,odds x (height n/3)=k)
    (D:∀ x∈A,2^(height n/3-42*height n/1000000)≤(A.filter fun y=>run y u=run x u).card)
    (x) (X:x∈A) :
    2^(height n/3-43*height n/1000000)≤
      (A.filter fun y=>run y u=run x u ∧
        2^(height n/3-44*height n/1000000)≤Nat.dist (x%2^(height n/3)) (y%2^(height n/3)) ∧ 2^(15*height n/100)≤
        Nat.dist (run (x%2^(height n/3)) (height n/3)) (run (y%2^(height n/3)) (height n/3))).card := by
  let r := height n/3
  let b := 2^(15*height n/100)
  let a := run (x%2^r) r
  let S := A.filter fun y => run y u=run x u
  let F := fun y => b≤Nat.dist a (run (y%2^r) r)
  let B := S.filter fun y => ¬F y
  let V := B.image fun y => y%2^r
  have eq : V.card=B.card := by
    apply card_image_of_injOn
    intro y Y z Z e
    obtain ⟨l,m⟩ := mem_filter.mp (mem_filter.mp Y).1
    obtain ⟨w,v⟩ := mem_filter.mp (mem_filter.mp Z).1
    exact inj l w (Prod.ext e (m.trans v.symm))
  have odd (y) (Y : y∈V) : odds y r=k := by
    obtain ⟨z,Z,rfl⟩ := mem_image.mp Y
    exact ((ForestMixedPrefix.prefix (x:=z) (y:=z%2^r) (r:=r)
      (Nat.mod_mod ..).symm r le_rfl).1).symm.trans (O z (mem_filter.mp (mem_filter.mp Z).1).1)
  have sub : (V.image fun y => run y r) ⊆ Ico (a-b) (a+b) := by
    intro y Y
    obtain ⟨z,Z,rfl⟩ := mem_image.mp Y
    obtain ⟨w,W,rfl⟩ := mem_image.mp Z
    have m := (mem_filter.mp W).2
    unfold F Nat.dist at m
    exact mem_Ico.mpr ⟨by omega,by omega⟩
  have size := (StripPoolRates.room h).1
  have fee : B.card ≤ 2^(r-43*height n/1000000) := by
    rw [←eq]
    rcases V.eq_empty_or_nonempty with E|N
    · simp [E]
    obtain ⟨v,I,minimal⟩ := exists_min_image V id N
    let m := r-43*height n/1000000-1
    have pow : 2^r*(b*2) ≤ 3^k*2^m := by
      have l : 2^(19*(k/12))≤3^k := by
        rw [pow_mul]
        apply (Nat.pow_le_pow_left (show 2^19≤(3:ℕ)^12 by decide) _).trans
        rw [←pow_mul]
        exact Nat.pow_le_pow_right (by decide) (by omega)
      apply le_trans _ (Nat.mul_le_mul_right _ l)
      unfold b
      rw [←pow_succ,←pow_add,←pow_add]
      apply Nat.pow_le_pow_right (by decide)
      unfold m r
      omega
    have span : V ⊆ Ico v (v+2^(r-43*height n/1000000)) := by
      intro y Y
      refine mem_Ico.mpr ⟨minimal y Y,?_⟩
      have l := (mem_Ico.mp (sub (mem_image_of_mem _ I))).1
      have u := (mem_Ico.mp (sub (mem_image_of_mem _ Y))).2
      have w := Nat.mul_le_mul_left (2^r) (show run y r ≤ run v r + b*2 by omega)
      rw [mul_add] at w
      have left := ForestSplitFiber.upper v r
      have right := OddCharge.ordered y r
      unfold OddCharge.top at left right
      unfold OddCharge.base at right
      rw [odd v I] at left
      rw [odd y Y] at right
      have low : 2^(r-k)≤2^m := Nat.pow_le_pow_right (by decide) (by unfold m r;omega)
      have cost := Nat.mul_le_mul_left (3^k) low
      have t : r-43*height n/1000000=m+1 := by unfold m r;omega
      apply Nat.lt_of_mul_lt_mul_left (a:=3^k)
      rw [t,pow_succ,mul_add,mul_comm (2^m),←mul_assoc,mul_comm (3^k) 2,mul_assoc]
      rw [mul_add] at left
      have := Nat.two_pow_pos r
      omega
    exact (card_le_card span).trans (by simp)
  have huge := (ForestOddTight.scale h).1
  unfold IslandPortRatioFutureScale.E at huge
  have total : 2^(r-43*height n/1000000)*4≤S.card := by
    rw [show (4:ℕ)=2^2 by decide, ←pow_add]
    exact le_trans (Nat.pow_le_pow_right (by decide) (by unfold r;omega)) (D x X)
  have split : (S.filter F).card+B.card=S.card := card_filter_add_card_filter_not F
  let t := 2^(r-44*height n/1000000)
  let G := fun y => t≤Nat.dist (x%2^r) (y%2^r)
  let U := (S.filter F).filter fun y => ¬G y
  have near : U.card ≤ 2^(r-43*height n/1000000) := by
    have subS : U⊆S := (filter_subset ..).trans (filter_subset ..)
    have q : U.card ≤ (Ico (x%2^r-t) (x%2^r+t)).card := by
      apply card_le_card_of_injOn (fun y => y%2^r)
      · intro y Y
        have cut := (mem_filter.mp Y).2
        unfold G Nat.dist at cut
        change y%2^r ∈ Ico (x%2^r-t) (x%2^r+t)
        exact mem_Ico.mpr ⟨by omega, by omega⟩
      intro y Y z Z e
      obtain ⟨l,m⟩ := mem_filter.mp (subS Y)
      obtain ⟨w,v⟩ := mem_filter.mp (subS Z)
      exact inj l w (Prod.ext e (m.trans v.symm))
    rw [Nat.card_Ico] at q
    apply le_trans (show U.card ≤ t*2 by omega)
    unfold t
    rw [←pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by unfold r;omega)
  have split2 : ((S.filter F).filter G).card+U.card=(S.filter F).card :=
    card_filter_add_card_filter_not G
  have w : 2^(r-43*height n/1000000)≤((S.filter F).filter G).card := by omega
  apply w.trans
  apply card_le_card
  intro y Y
  obtain ⟨Y,g⟩ := mem_filter.mp Y
  obtain ⟨Y,f⟩ := mem_filter.mp Y
  obtain ⟨Y,e⟩ := mem_filter.mp Y
  exact mem_filter.mpr ⟨Y,e,g,f⟩

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestBandFar.far, #[`ForestSplitFiber.upper,`OddCharge.ordered,`ForestMixedPrefix.prefix,`Finset.card_image_of_injOn])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestBandFar
