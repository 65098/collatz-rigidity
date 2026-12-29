import ForestOddJoint
namespace ForestOddEarlyCount
open ForestGateFamily Clock24 CrossScale Finset ForestOddTight IslandPortRatioRelayTop

theorem weight (B : ℕ) :
    (∑ x∈range (2^B), 3^(B-odds x B)) = (4:ℕ)^B := by
  induction B with
  | zero => simp [odds]
  | succ B ih =>
    rw [pow_succ 2,mul_two,sum_range_add,←sum_add_distrib,pow_succ 4,←ih,sum_mul]
    apply sum_congr rfl
    intro x _
    have w := DeepFork.shadow x 1 B
    simp only [mul_one] at w
    have h := ForestGateFiber.oddCount x B
    obtain ⟨k,e⟩ := (show Odd (3:ℕ) from ⟨1,rfl⟩).pow (n:=odds x B)
    rw [add_comm (2^B) x,odds,odds,w.1,w.2]
    have q : (run x B+3^odds x B)%2 = 1-run x B%2 := by omega
    rw [q]
    have sub : B+1-odds x B=B-odds x B+1 := by omega
    rcases show run x B%2=0 ∨ run x B%2=1 by omega with h0|h1
    · rw [h0,Nat.sub_zero,add_zero,sub,Nat.add_sub_add_right,pow_succ]; ring
    rw [h1,Nat.sub_self,add_zero,sub,Nat.add_sub_add_right,pow_succ]; ring

theorem count {n u p : ℕ} {W : Finset ℕ} (h:2^128≤n)
    (B : 2^(height n/3+gate n-40*height n/1000000)<2*W.card)
    (H : ∀ x∈W,x≤2^(top n)) (L : ∀ x∈W,odds x u=p)
    (U : height n/3≤u+height n/1000) : height n/10≤p := by
  by_contra! small
  have size := (StripPoolRates.room h).1
  let r := height n/3-height n/1000
  let c := top n+1-r
  let S := (range (2^r)).filter fun x => odds x r≤p
  have card : W.card ≤ S.card*2^c := by
    rw [←card_range (2^c),←card_product]
    apply card_le_card_of_injOn (fun x => (x%2^r,x/2^r))
    · intro x X
      apply mem_product.mpr
      refine ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (Nat.two_pow_pos _)),?_⟩,mem_range.mpr ?_⟩
      · have a := (ForestMixedPrefix.prefix (x:=x%2^r) (y:=x) (r:=r) (Nat.mod_mod ..) r le_rfl).1
        have b := ChargeLanding.splitOdds x r (u-r)
        rw [Nat.add_sub_of_le (show r≤u by unfold r;omega),L x X] at b
        change odds (x%2^r) r ≤ p
        rw [a]
        omega
      · rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _),←pow_add]
        exact (H x X).trans_lt (Nat.pow_lt_pow_right (by decide) (by unfold c;omega))
    · intro x _ y _ eq
      obtain ⟨a,b⟩ := Prod.mk.inj eq
      simpa only [a,b,Nat.mod_add_div] using (Nat.mod_add_div x (2^r)).symm
  let m := (r-p)/12
  have s : S.card * 2^(19*m) ≤ 2^(2*r) := by
    rw [pow_mul 2 2,show (2:ℕ)^2=4 by decide,←weight,←smul_eq_mul,←sum_const]
    apply le_trans _ (sum_le_sum_of_subset (show S⊆range (2^r) from filter_subset ..))
    apply sum_le_sum
    intro i I
    have := (mem_filter.mp I).2
    rw [pow_mul]
    apply (Nat.pow_le_pow_left (show 2^19≤(3:ℕ)^12 by decide) m).trans
    rw [←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by unfold m;omega)
  have v := Nat.mul_lt_mul_of_pos_right (B.trans_le (Nat.mul_le_mul_left _ card)) (Nat.two_pow_pos (19*m))
  have w : 2*(S.card*2^c)*2^(19*m) ≤ 2^(1+c+2*r) := by
    rw [pow_add,pow_add,pow_one]
    exact le_trans (by apply le_of_eq;ring) (Nat.mul_le_mul_left (2*2^c) s)
  apply (v.trans_le w).not_ge
  rw [←pow_add]
  apply Nat.pow_le_pow_right (by decide)
  unfold c m r gate top
  omega

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestOddEarlyCount.weight, #[`DeepFork.shadow,`ForestGateFiber.oddCount]),
      (`ForestOddEarlyCount.count, #[`ForestOddEarlyCount.weight,`ChargeLanding.splitOdds,`ForestMixedPrefix.prefix])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestOddEarlyCount
