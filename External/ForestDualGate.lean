import StripGateWide
import IslandPortGateLists

namespace ForestDualGate
open StripGateClock StripGatePixel StripGateShare ForestGateFamily ForestGateUniversal
open GateTest FloorVisits CrossScale ForestGateKept Filter Finset Classical
open StripGateWide (during)
noncomputable section

def tight (n : ℕ) := 2^(IslandPortGateNormal.lower n) /
  ((n+1)*((n+2)^6+1)^4*2^(gap ((n+2)^6)))
def cap (n : ℕ) := tight n*(n+1)
def bits (n : ℕ) := IslandPortGateNormal.lower n

theorem secondCost {j n : ℕ} (u : InBlock j n) :
    (j+1)^4 * cap n ≤ 2^span j (IslandPortGateNormal.lower n) := by
  let J := (n+2)^6
  have l : j≤J := u.2
  have g : gap j ≤ gap J := by
    have e := u.1
    exact Nat.succ_le_succ (Nat.le_of_lt_succ ((Nat.log2_lt (by omega : 6*j≠0)).mpr
      ((Nat.mul_le_mul_left 6 l).trans_lt Nat.lt_log2_self)))
  apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos (gap j))
  calc
    _ ≤ (J+1)^4 * cap n * 2^gap J :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.succ_le_succ l) 4))
        (Nat.pow_le_pow_right (by decide) g)
    _ = tight n * ((n+1)*(J+1)^4*2^gap J) := by unfold cap; ring
    _ ≤ 2^IslandPortGateNormal.lower n := Nat.div_mul_le_self _ _
    _ ≤ _ := by rw [← pow_add]; apply Nat.pow_le_pow_right (by decide); unfold span; omega

theorem params {j n : ℕ} (a : 2^128≤n) (u : InBlock j n) :
    valid j (height n) (bits n) ∧ (j+1)^2*cap n≤2^(bits n) := by
  obtain ⟨h,e,b,f,_⟩ := ForestGatePaths.size (by omega : 20≤n) u.1 u.2
  obtain ⟨_,_,_,r,t,_⟩ := IslandPortGateLists.scale a u
  refine ⟨⟨h,e,b,f,?_⟩,?_⟩
  · unfold bits IslandPortGateNormal.lower span
    omega
  apply (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega : 0<j+1) (by decide : 2≤4))).trans
  exact (secondCost u).trans
    (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))

def phaseSet (N : ℕ) (F : ℕ → Finset ℕ) (j : ℕ) :=
  if a : ∃ n, during N j n then part j (height a.choose) (bits a.choose) (F a.choose) else ∅

theorem paid {N : ℕ} (a : 2^128≤N) {F : ℕ → Finset ℕ} (p : ∀ n, N≤n → (F n).card≤cap n) :
    Summable (scaled (phaseSet N F)) := by
  obtain ⟨C,c,g⟩ := StripGateShare.bound
  have z : Summable (fun h : ℕ => 1/((h:ℝ)+1)^2) := by
    simpa using (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by decide : 1<2))
  apply Summable.of_nonneg_of_le (fun _ => by unfold scaled;positivity) _ (z.mul_left C)
  intro j
  unfold scaled phaseSet
  split
  next b =>
    obtain ⟨l,u⟩ := b.choose_spec
    obtain ⟨v,t⟩ := params (a.trans l) u
    apply le_trans (div_le_self (by positivity) (by simp : (1:ℝ)≤1+j.sqrt))
    apply (g v (F b.choose)).trans
    apply mul_le_mul_of_nonneg_left _ c
    rw [bill,div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm]
    exact_mod_cast (Nat.mul_le_mul_left _ (p _ l)).trans t
  simp only [card_empty,Nat.cast_zero,zero_div]
  positivity

def U (D : Book) (N : ℕ) (F : ℕ → Finset ℕ) (j : ℕ) :=
  P D j \ (StripGateRepeat.bad j ∪ phaseSet N F j)

theorem survives {D : Book} (s : ForestGateTrim.Small D) {N : ℕ} (a : 2^128≤N)
    {F : ℕ → Finset ℕ} (p : ∀ n, N≤n → (F n).card≤cap n)
    (v : ∃ x, 0<x ∧ ¬Converges x) : ¬Summable (scaled (U D N F)) := by
  rintro f
  obtain ⟨x,l,h⟩ := v
  apply h
  apply (ForestGateKept.criterion s).mpr _ x l
  have t : Summable (scaled StripGateRepeat.bad) := by
    apply Summable.of_nonneg_of_le (fun _ => by unfold scaled;positivity) _
      (StripGateRepeat.paid.mul_left 8)
    intro i
    exact (cost _ i).trans_eq (by unfold GuardSourceTower.mass;rw [pow_succ];field_simp;ring)
  apply Summable.of_nonneg_of_le (fun _ => by unfold scaled;positivity) _ (f.add (t.add (paid a p)))
  intro j
  have b : P D j ⊆ U D N F j ∪ (StripGateRepeat.bad j ∪ phaseSet N F j) := by
    intro y m
    by_cases e : y∈StripGateRepeat.bad j ∪ phaseSet N F j
    · exact mem_union_right _ e
    exact mem_union_left _ (mem_sdiff.mpr ⟨m,e⟩)
  simp only [scaled,← add_div,← Nat.cast_add]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact Nat.cast_le.mpr ((card_le_card b).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_union_le _ _) _)))

theorem avoid {D : Book} {N : ℕ} {F : ℕ → Finset ℕ} {j n x m z : ℕ}
    (h : x∈U D N F j) (u : during N j n) (q : Landing (2^height n) x z m) :
    phase j (bits n) z m (Clock24.odds x m) ∉ F n := by
  obtain ⟨a,d⟩ := mem_sdiff.mp h
  intro t
  apply d
  apply mem_union_right
  have w : ∃ k, during N j k := ⟨n,u⟩
  rw [phaseSet,dif_pos w,ForestGateUniversal.unique w.choose_spec.2 u.2]
  exact mem_filter.mpr ⟨(mem_sdiff.mp (ForestGateKept.sub D j a)).1,z,m,q,t⟩
end
open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestDualGate.secondCost, #[`Nat.div_mul_le_self]),
      (`ForestDualGate.params, #[`IslandPortGateLists.scale, `ForestDualGate.secondCost]),
      (`ForestDualGate.paid, #[`ForestDualGate.params, `StripGateShare.bound]),
      (`ForestDualGate.survives, #[`ForestGateKept.criterion, `StripGateRepeat.paid, `ForestDualGate.paid]),
      (`ForestDualGate.avoid, #[`ForestGateKept.sub, `ForestGateUniversal.unique])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestDualGate
