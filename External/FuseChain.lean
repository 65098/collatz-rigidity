import FuseSharp
namespace FuseChain
open Finset Classical GateTest FuseTime FuseWarm FuseUniform
noncomputable section

def together (t r y : ℕ) := ∀ i ≤ r, CrossScale.run (y+i) t = CrossScale.run y t
def breaks (t r x N : ℕ) := (range N).filter fun i => ¬together t r (x+i)
def badRun (r y : ℕ) := ∀ i ≤ r, ¬Converges (y+i)

theorem witness {t r y : ℕ} (e : ¬together t r y) :
    ∃ j ∈ range r, CrossScale.run (y+j) t ≠ CrossScale.run (y+j+1) t := by
  by_contra! f
  apply e
  intro i a
  induction i with
  | zero => simp
  | succ i ih =>
    rw [←Nat.add_assoc,←f i (mem_range.mpr a)]
    exact ih (by omega)

theorem segment {T H : ℕ} (u : Ready T) (p : 0 < H) (r x : ℕ) :
    (H:ℝ)*(breaks (H*H) r x (2^(H*H))).card ≤ r*(price T 0*2^(H*H)) := by
  let t := H*H
  let V := fun j => (range (2^t)).filter fun i =>
    CrossScale.run (x+j+i) t ≠ CrossScale.run (x+j+i+1) t
  have s : breaks t r x (2^t) ⊆ (range r).biUnion V := by
    intro i I
    obtain ⟨a,h⟩ := mem_filter.mp I
    obtain ⟨j,b,f⟩ := witness h
    refine mem_biUnion.mpr ⟨j,b,mem_filter.mpr ⟨a,?_⟩⟩
    rw [show x+j+i=x+i+j by omega];exact f
  have b : ((breaks t r x (2^t)).card:ℝ) ≤ ∑ j ∈ range r, ((V j).card:ℝ) :=
    by exact_mod_cast (card_le_card s).trans card_biUnion_le
  apply (mul_le_mul_of_nonneg_left b (Nat.cast_nonneg H)).trans
  rw [mul_sum,←nsmul_eq_mul r,←card_range r,←sum_const,card_range]
  apply sum_le_sum
  intro j _
  change (H:ℝ)*(FuseSharp.count (H*H) (x+j):ℝ) ≤ _
  rw [FuseSharp.exactCount]
  have l := wide (h:=0) (c:=1) u p (le_refl 0) (by decide)
  simp only [clock,mul_zero,add_zero,Nat.cast_one] at l
  apply (mul_le_mul_of_nonneg_left (FuseCount.adjacent (H*H) (x+j)) (Nat.cast_nonneg H)).trans
  rw [mul_left_comm,mul_comm (price T 0)]
  exact mul_le_mul_of_nonneg_left l (by positivity)

theorem retain (t r x N : ℕ) :
    FuseLocal.rootSet x N ⊆ ((range N).filter fun i => together t r (x+i) ∧ badRun r (x+i)) ∪ breaks t r x N := by
  intro i I
  obtain ⟨l,f⟩ := mem_filter.mp I
  by_cases v : together t r (x+i)
  · apply mem_union_left
    refine mem_filter.mpr ⟨l,v,?_⟩
    intro j b e
    apply f
    apply (WordCover.reach _ t).mpr
    rw [←v j b]
    exact (WordCover.reach _ t).mp e
  exact mem_union_right _ (mem_filter.mpr ⟨l,v⟩)


/-- Both the length and the number of starts are controlled. The
    intervals counted by their left endpoints can overlap. -/
theorem necessary (bad : ∃ x, 0 < x ∧ ¬Converges x) :
    ∃ d b L : ℕ, 0 < d ∧ 0 < b ∧ ∀ H ≥ L,
      let N := 2^(H*H)
      N ≤ 2*d*((range N).filter fun i =>
        together (H*H) (H/b) (N+i) ∧ badRun (H/b) (N+i)).card := by
  obtain ⟨T,u⟩ := ready
  obtain ⟨d,L,w⟩ := BoundaryDensity.both bad
  have dp : 0 < d := by
    have z := (w (L+1) (by omega)).2
    by_contra! a
    rw [show d=0 by omega,zero_mul] at z;omega
  obtain ⟨b,f⟩ := exists_nat_gt (2*d*price T 0)
  have e := FuseShift.positive T 0
  have g : 0 < (b:ℝ) := lt_of_le_of_lt (by positivity) f
  refine ⟨d,b,L+1,dp,by exact_mod_cast g,?_⟩
  intro H h N
  have p : 0 < H := by omega
  have l : L ≤ N := (show L ≤ H by omega).trans
    ((Nat.le_mul_of_pos_right H p).trans Nat.lt_two_pow_self.le)
  have t : N ≤ d*(FuseLocal.rootSet N N).card := by rw [FuseLocal.tally];exact (w _ l).2
  have a := (card_le_card (retain (H*H) (H/b) N N)).trans (card_union_le ..)
  have v : 2*d*(breaks (H*H) (H/b) N N).card ≤ N := by
    have j : (2:ℝ)*d*price T 0*(H/b:ℕ) ≤ H := by
      have y : (b:ℝ)*(H/b:ℕ) ≤ H := by exact_mod_cast Nat.mul_div_le H b
      exact (mul_le_mul_of_nonneg_right f.le (by positivity)).trans y
    have q := segment u p (H/b) N
    have eq : (N:ℝ) = 2^(H*H) := by unfold N;push_cast;rfl
    have z : (2:ℝ)*d*(breaks (H*H) (H/b) N N).card ≤ N := by
      apply le_of_mul_le_mul_left _ (show 0 < (H:ℝ) by positivity)
      rw [←eq] at q
      linarith only [mul_le_mul_of_nonneg_left q (Nat.cast_nonneg (α:=ℝ) d),
        mul_le_mul_of_nonneg_right j (Nat.cast_nonneg (α:=ℝ) N)]
    exact_mod_cast z
  linarith only [t,v,Nat.mul_le_mul_left d a]
open Lean in
run_cmd do
  let env ← getEnv
  for (n,deps) in #[
    (`FuseChain.witness, #[]),
    (`FuseChain.segment, #[`FuseChain.witness,`FuseSharp.exactCount,`FuseWarm.wide,`FuseCount.adjacent]),
    (`FuseChain.retain, #[`WordCover.reach]),
    (`FuseChain.necessary, #[`FuseChain.segment,`FuseChain.retain,`BoundaryDensity.both,`FuseTime.ready])] do
    let some ci := env.find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep} for {n}"
    logInfo m!"Checked {n} {axs}"
end
end FuseChain
