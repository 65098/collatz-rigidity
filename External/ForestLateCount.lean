import ForestLateStrip
import ForestLateList

namespace ForestLateCount
open GuardDualFuture GuardDualTable GuardDualShift ForestLateList ForestGateFamily
open Finset Classical
noncomputable section
variable {n : ℕ} {S : Finset ℕ} {D : ℕ → Data n}

theorem rescale {a b c d x y R : ℕ} (p : 0<b) (e : a*d=c*b)
    (u : a*x≤b*y+24*b*R) (v : b*y≤a*x+24*b*R) :
    c*x≤d*y+24*d*R ∧ d*y≤c*x+24*d*R := by
  constructor
  · apply Nat.le_of_mul_le_mul_left _ p
    linarith only [Nat.mul_le_mul_left d u,congrArg (fun z => z*x) e]
  apply Nat.le_of_mul_le_mul_left _ p
  linarith only [Nat.mul_le_mul_left d v,congrArg (fun z => z*x) e]

theorem count (g : Ordered S D) {r} (w : r∈S) {j l : Fin (n+1)}
    (d : (D r).h l+9≤(D r).h j)
    {K R : ℕ} (k : 1≤K) (p : 2^height n≤K*R) (T : ℕ) :
    (S.filter fun i => Near K T ((D i).z j) ((D i).v l)).card ≤ (2*T+1)*7*(3*R+1) := by
  let B := den T
  let F := fun c => S.filter fun i =>
    shift j l c B (D i)∈Icc (-(↑(24*B*R:ℕ):ℤ)) (-(↑(24*B*R:ℕ):ℤ)+(48*B*R:ℕ))
  let U := (nums T).filter fun c => c≤8*B
  have h : U.card ≤ (2*T+1)*7 := (card_filter_le ..).trans (ForestLateList.size T)
  have sub : (S.filter fun i => Near K T ((D i).z j) ((D i).v l))⊆U.biUnion F := by
    intro i v
    obtain ⟨a,b⟩ := mem_filter.mp v
    obtain ⟨x,s,y,t,u,f,z,r1,r2⟩ := ForestLateStrip.cover k p (g.1.1.1 i a) b
    obtain ⟨c,m,e⟩ := ForestLateList.mem s t f z
    have cb : c≤8*B := by
      apply Nat.le_of_mul_le_mul_right _ u
      rw [← e,mul_right_comm 8]
      exact Nat.mul_le_mul_right _ f
    obtain ⟨x1,x2⟩ := rescale u e r1 r2
    refine mem_biUnion.mpr ⟨c,mem_filter.mpr ⟨m,cb⟩,mem_filter.mpr ⟨a,mem_Icc.mpr ?_⟩⟩
    unfold shift B
    zify at x1 x2
    push_cast
    constructor <;> linarith only [x1,x2]
  apply ((card_le_card sub).trans card_biUnion_le).trans
  apply le_trans _ (Nat.mul_le_mul_right _ h)
  rw [← smul_eq_mul]
  apply sum_le_card_nsmul
  intro c v
  have f : c≤8*B := (mem_filter.mp v).2
  have pos : 0<B := by unfold B den A; positivity
  apply (interval g w d (by omega : 48*c≤B*2^9) pos (-(↑(24*B*R:ℕ):ℤ)) (48*B*R)).trans
  apply Nat.add_le_add_right
  apply Nat.div_le_of_le_mul
  linarith only [Nat.zero_le (B*R)]

end

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestLateCount.rescale, #[`Nat.le_of_mul_le_mul_left]),
      (`ForestLateCount.count, #[`ForestLateCount.rescale,`ForestLateList.mem,
        `ForestLateList.size,`ForestLateStrip.cover,`GuardDualShift.interval])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end ForestLateCount
