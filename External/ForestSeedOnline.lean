import StripPoolOnline

-- Adapted from StripPoolPolicy.prices and StripPoolOnline.build.
namespace ForestSeedOnline
open StripPoolOnline
open GuardDualTable GuardLinkFan ForestGateFamily Finset Classical GateTest Filter
open StripPoolFork StripPoolTrace StripPoolSample StripPoolCharge StripPoolChoice
open StripPoolPacking StripPoolAfter StripNearTest StripPoolPolicy IslandPortRatioOrdered
open IslandPortRatioPoolMatch IslandPortRatioPoolWord ForestPoolPairs
noncomputable section
variable {n : ℕ}
theorem prices (a : 2^128≤n) :
    count n*((num n+1)*fee n)*factor n≤room n/4 := by
  have b : 1000*(20*(n+2)+100) ≤ height n := by
    rw [height,Nat.le_div_iff_mul_le (by decide : 0<10)]
    have l : 1000≤n := by omega
    clear a
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le l
    ring_nf;omega
  have e : M n+1≤2^(6*(n+2)+3) := by
    have v := Nat.pow_le_pow_left (Nat.lt_two_pow_self : n+2<2^(n+2)).le 6
    have w := Nat.pow_pos (Nat.two_pow_pos (n+2)) (n:=6)
    rw [pow_add,pow_mul'];unfold M;omega
  have p : fee n≤2^((n+1)+(1+(6*(n+2)+3))) := by
    rw [pow_add,pow_add 2 1]
    exact Nat.mul_le_mul (Nat.lt_two_pow_self : n+1<2^(n+1)).le (Nat.mul_le_mul_left 2 e)
  have u : num n+1 ≤ 2^(937*height n/1000+1) := by
    unfold num;rw [pow_succ];have := Nat.two_pow_pos (937*height n/1000);omega
  apply (Nat.mul_le_mul_right (factor n) (Nat.mul_le_mul_left _ (Nat.mul_le_mul u p))).trans
  rw [Nat.le_div_iff_mul_le (by decide : 0<4),StripPoolPolicy.count,room,factor,←pow_add,←pow_add,←pow_add,show (4:ℕ)=2^2 by decide,←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by unfold speed;omega)

theorem build (h : Ready n) {r : Rule n} (p : allowed r) (Z : Finset ℕ) (z : Z.card≤room n/4) {m : ℕ} (l : m≤count n) :
    ∃ f : ℕ → Sample n, Ordered m (fun _ => True) f ∧ Chose r f m ∧
      ∀ i<m,(lot (f i)).card≤(num n+1)*fee n ∧ Z⊆(f i).1.U := by
  have a := h.1
  have c := (Nat.mul_le_mul_right (factor n)
    (Nat.mul_le_mul_right ((num n+1)*fee n) l)).trans (ForestSeedOnline.prices a)
  induction m with
  | zero =>
    obtain ⟨P,_⟩ := chooseNow h (can a) ∅ (by simp)
    exact ⟨fun _ => P,by simp [Ordered],by simp [Chose],by simp⟩
  | succ m ih =>
    have t := (Nat.mul_le_mul_right (factor n)
      (Nat.mul_le_mul_right ((num n+1)*fee n) (Nat.le_succ m))).trans c
    obtain ⟨f,⟨prev,d⟩,old,s⟩ := ih ((Nat.le_succ m).trans l) t
    let U := (range m).biUnion fun i => lot (f i)
    have k : U.card≤m*((num n+1)*fee n) := by
      apply card_biUnion_le.trans
      apply (sum_le_card_nsmul _ _ _ (fun i t => (s i (mem_range.mp t)).1)).trans
      rw [smul_eq_mul,card_range]
    have extraBound := (StripPoolAfter.size n U).trans ((Nat.mul_le_mul_right _ k).trans t)
    have fits : (extra n U ∪ Z).card ≤ room n/2 :=
      (card_union_le _ _).trans (by omega)
    obtain ⟨P,v,g,l0,t0⟩ := chooseNow h (p m l (fun i => f i.val)) (extra n U ∪ Z) fits
    let f' := fun i => if i=m then P else f i
    have eq (i) (b : i≤m) : (fun j : Fin i => f' j.val)=(fun j : Fin i => f j.val) := by
      funext j
      exact if_neg (by have := j.isLt;omega)
    refine ⟨f',⟨?_,?_⟩,?_,?_⟩
    · intro i e
      unfold f';split
      · exact ⟨v,trivial⟩
      exact prev i (by omega)
    · intro j e i u
      unfold f'
      rw [if_neg (show i≠m by omega)]
      split
      · intro y o z h
        have b0 : y∈U := mem_biUnion.mpr ⟨i,mem_range.mpr (by omega),o⟩
        obtain ⟨w,w0,h0⟩ := mem_biUnion.mp h
        obtain ⟨x,x0,h1⟩ := mem_biUnion.mp h0
        have r0 : Valid (P.1,{(w,x)}) := by
          refine ⟨v.1,?_⟩
          intro e f0
          rw [mem_singleton.mp f0];exact ⟨w0,x0⟩
        have r1 : z∈lot (P.1,{(w,x)}) := mem_biUnion.mpr ⟨(w,x),mem_singleton_self _,h1⟩
        obtain ⟨A,B⟩ := facts r0 (mem_singleton_self _)
        apply lift (StripPreSpan.size a (A.2 0).1).1 U b0 (inside a (prev i (by omega)).1 o) (inside a r0 r1)
        intro y0 d0 s0
        exact (StripPoolTrace.far a A B v.1.1 (t0 (mem_union_left _ d0)) s0 h1).2
      exact d j (by omega) i u
    · intro i e
      rw [eq i (by omega)]
      rcases (Nat.le_of_lt_succ e).eq_or_lt with rfl|u
      · simpa [f'] using g
      simpa only [f',if_neg u.ne] using old i u
    intro i e
    unfold f';split
    · exact ⟨StripPoolSample.size l0,fun _ h => t0 (mem_union_right _ h)⟩
    exact s i (by omega)
end

open Lean in
run_cmd do
  for (n, deps) in #[
      (`ForestSeedOnline.prices, #[`Nat.lt_two_pow_self, `StripPoolCharge.room]),
      (`ForestSeedOnline.build, #[`ForestSeedOnline.prices, `StripPoolOnline.chooseNow,
        `StripPoolAfter.size, `Finset.card_union_le, `StripPoolTrace.far])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestSeedOnline
