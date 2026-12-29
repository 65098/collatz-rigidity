import DensityFast
import DensityFloor

namespace DensityLanding
open Finset Classical FloorVisits CrossScale Clock24 HeightGain TernaryBand
open IslandPortRatioRelayFiber PortResidualBand DensityDescent DensityFast
noncomputable section
variable {x y z s b n t H d : ℕ}

theorem narrow (a : Band s x) (u : Band s y)
    (p : Landing (2^b) x z t) (q : Landing (2^b) y z t)
    (h : 2*t ≤ z) : odds x t < odds y t + 2 := by
  have A := (GuardPackSpace.line p rfl).1
  have B := (GuardPackSpace.line q rfl).2
  have r := Competition.oddsBound y t
  have g := Nat.mul_le_mul_left (2^t) (show 2*odds y t ≤ z by omega)
  have j := Nat.mul_lt_mul_of_pos_left u.2 (by positivity : 0 < 3^odds y t)
  rw [pow_succ] at j
  by_contra! e
  have w := (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 3) e) a.1).trans A
  rw [pow_add] at w
  linarith only [g,j,B,w,Nat.zero_le (3^odds y t*3^s)]

def group (s b z t i : ℕ) := (Ico (3^s) (3^(s+1))).filter fun y =>
  Landing (2^b) y z t ∧ odds y t % 2 = i

theorem size (v : b ≤ bits s) (u : 2^(b-1) ≤ z)
    (w : t < steps (bits s)) (h : 2*t ≤ z) (i : ℕ) :
    (group s b z t i).card ≤ widthE b (bits s) := by
  rcases (group s b z t i).eq_empty_or_nonempty with e|⟨x,X⟩
  · simp [e]
  obtain ⟨a,p,r⟩ := mem_filter.mp X
  apply le_trans _ (IslandPortRatioRelayFiber.count (r:=0) v u w (odds x t))
  apply card_le_card
  intro y Y
  obtain ⟨k,q,f⟩ := mem_filter.mp Y
  have A : Band s x := mem_Ico.mp a
  have B : Band s y := mem_Ico.mp k
  have l := narrow A B p q h
  have m := narrow B A q p h
  have j := (B.2.trans (width s).1).trans
    (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self _))
  exact mem_filter.mpr ⟨mem_range.mpr j,j.le,q,by simp only [add_zero]; omega⟩

def unresolved (b H : ℕ) := (Icc (2^(b-1)) (2^b)).filter fun z => ¬Safe H z

theorem landing (a : y ∈ fast d H s) (lo : PortResidualDrop.stop (bits s) ≤ b)
    (hi : b ≤ s) (big : 2^(6*bits s) ≤ H) :
    ∃ t < steps (bits s), ∃ z ∈ unresolved b H, Landing (2^b) y z t := by
  obtain ⟨j,w,r⟩ := hit a
  have A := (limits (mem_sdiff.mp a).1).2.1
  obtain ⟨t,u,f⟩ := FloorUnion.least (P:=fun i => run y i ≤ 2^b)
    ⟨j,r.trans (Nat.pow_le_pow_right (by decide) lo)⟩
  have g := f j (r.trans (Nat.pow_le_pow_right (by decide) lo))
  have l : Landing (2^b) y (run y t) t :=
    ⟨rfl,u,fun i e => Nat.lt_of_not_ge (fun m => (f i m).not_gt e)⟩
  have v : 2^(b-1) ≤ run y t := by
    cases t with
    | zero =>
      exact (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : b-1 ≤ s)).trans
          ((Nat.pow_le_pow_left (by decide) _).trans A.1)
    | succ t =>
      have p := l.2.2 t (Nat.lt_succ_self t)
      have c : 0 < b := by unfold PortResidualDrop.stop at lo; omega
      have e : 2^b = 2^(b-1)*2 := by rw [←pow_succ,Nat.sub_add_cancel c]
      rw [run]
      unfold T
      split <;> omega
  have bound (i : ℕ) : run y i ≤ 2^(bits s+i) := by
    induction i with
    | zero => exact (A.2.trans (width s).1).le
    | succ i ih =>
      rw [run,←Nat.add_assoc,pow_succ]
      unfold T
      split <;> omega
  have m : 2 ≤ H :=
    (Nat.pow_le_pow_right (by decide : 0 < 2)
      (by unfold bits;omega : 1 ≤ 6*bits s)).trans big
  have e := safePrefix H y t m (fun i I => (bound i).trans
    ((Nat.pow_le_pow_right (by decide) (by omega : bits s+i ≤ 6*bits s)).trans big))
  exact ⟨t,by unfold steps;omega,_,mem_filter.mpr ⟨mem_Icc.mpr ⟨v,u⟩,
    fun k => (atLayer.mp (mem_sdiff.mp a).1).2 (e.mpr k)⟩,l⟩

theorem price (lo : PortResidualDrop.stop (bits s) ≤ b) (hi : b ≤ s)
    (big : 2^(6*bits s) ≤ H) (wide : 2*steps (bits s) ≤ 2^(b-1)) :
    (fast d H s).card ≤ (unresolved b H).card * (steps (bits s)*2) * widthE b (bits s) := by
  let J := unresolved b H ×ˢ (range (steps (bits s)) ×ˢ range 2)
  let G := fun w : ℕ × ℕ × ℕ => group s b w.1 w.2.1 w.2.2
  have sub : fast d H s ⊆ J.biUnion G := by
    intro y Y
    obtain ⟨t,T,z,Z,l⟩ := landing Y lo hi big
    exact mem_biUnion.mpr ⟨(z,t,odds y t % 2),mem_product.mpr ⟨Z,mem_product.mpr
      ⟨mem_range.mpr T,mem_range.mpr (Nat.mod_lt _ (by decide))⟩⟩,
      mem_filter.mpr ⟨mem_Ico.mpr (limits (mem_sdiff.mp Y).1).2.1,l,rfl⟩⟩
  apply (card_le_card sub).trans
  apply card_biUnion_le.trans
  apply (sum_le_card_nsmul _ _ (widthE b (bits s)) ?_).trans
  · simp [J,smul_eq_mul]
  intro w W
  obtain ⟨a,v⟩ := mem_product.mp W
  have h := (mem_Icc.mp (mem_filter.mp a).1).1
  have t := mem_range.mp (mem_product.mp v).1
  exact size (hi.trans (width s).2.2) h t (by omega) _

/-- In normalized counts only a quadratic clock factor remains. -/
theorem normalized (lo : PortResidualDrop.stop (bits s) ≤ b) (hi : b ≤ s)
    (big : 2^(6*bits s) ≤ H) (wide : 2*steps (bits s) ≤ 2^(b-1)) :
    (fast d H s).card * 2^b ≤
      48 * steps (bits s)^2 * 3^s * (unresolved b H).card := by
  apply le_trans (Nat.mul_le_mul_right (2^b) (price lo hi big wide))
  have h := hi.trans (width s).2.2
  have e : 2^(bits s+2-b)*2^b ≤ 6*3^s*4 := by
    rw [←pow_add,Nat.sub_add_cancel (by omega : b ≤ bits s+2),pow_add]
    exact Nat.mul_le_mul_right _ (width s).2.1
  unfold widthE
  convert Nat.mul_le_mul_left ((unresolved b H).card * 2 * steps (bits s)^2) e using 1 <;> ring

open Lean in
run_cmd do
  let env ← getEnv
  for (n, dep) in #[
      (`DensityFloor.square_obstruction,`DensityFloor.impossible),
      (`DensityRange.sufficient,`CollatzDensity.necessaryCenter),
      (`DensityFast.sufficient,`DensityRange.sufficient),
      (`DensityFast.absorb,`DensityFast.split),
      (`DensityFast.split,`DensityDescent.small),
      (`DensityLanding.normalized,`DensityLanding.price),
      (`DensityLanding.price,`DensityLanding.landing),
      (`DensityLanding.price,`DensityLanding.size),
      (`DensityLanding.size,`DensityLanding.narrow),
      (`DensityLanding.landing,`DensityFast.hit)] do
    let some ci := env.find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep} for {n}"
    logInfo m!"Checked {n} {axs}"
end
end DensityLanding
