import GuardLinkCrowd
import StripLooseAll
namespace ForestFanSafe
open GuardDualTable StripRectThrough GuardLinkFan Finset Classical StripLooseAll
noncomputable section
variable {n : ℕ} {F : Data n} {j r k : Fin (n+1)} {L R : Finset ℕ} {z v : ℕ}
def eligible (P : Port n) := (P.S.erase P.i).filter fun i =>
  Universal (StripLooseKey.amount n+1) (P.D i)
def values (P : Port n) := (eligible P).image (mid P)
theorem many (a : 2^128≤n) {P : Port n} (g : Chosen F j r k L R z v P) :
    N n/2-1 ≤ (values P).card := by
  obtain ⟨W,u,h,t⟩ := half a g.1.1
  have s : W.erase P.i ⊆ eligible P := by
    intro i b
    obtain ⟨e,f⟩ := mem_erase.mp b
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨e,u f⟩,t i f⟩
  have p := (ForestCoreSync.matching g.1.1.1.1.1.1.1.1 P.b P.b).1
  apply le_trans _ (card_le_card (image_subset_image (f:=mid P) s))
  unfold mid
  rw [card_image_of_injOn (p.mono (coe_subset.mpr ((erase_subset _ _).trans u)))]
  have m : N n ≤ P.S.card := g.1.1.1.2.2
  by_cases e : P.i ∈ W
  · rw [card_erase_of_mem e]; omega
  rw [erase_eq_of_notMem e]; omega

def unionSet (R : Finset ℕ) (D : ℕ → Port n) := R.biUnion fun v => values (D v)
def hits (R : Finset ℕ) (D : ℕ → Port n) (y : ℕ) :=
  R.filter fun v => y∈values (D v)
def frequent (R : Finset ℕ) (D : ℕ → Port n) (q : ℕ) :=
  (unionSet R D).filter fun y => q<(hits R D y).card
theorem mass (a : 2^128≤n) {D : ℕ → Port n} (h : ∀ v∈R, Chosen F j r k L R z v (D v)) (q : ℕ) :
    R.card*(N n/2-1) ≤ q*(unionSet R D).card+R.card*(frequent R D q).card := by
  have e : ∑ v∈R,(values (D v)).card=∑ y∈unionSet R D,(hits R D y).card := by
    have b (v) (t : v∈R) : values (D v)=(unionSet R D).filter fun y => y∈values (D v) := by
      ext y
      exact ⟨fun w => mem_filter.mpr ⟨mem_biUnion.mpr ⟨v,t,w⟩,w⟩,fun w => (mem_filter.mp w).2⟩
    simp_rw [hits,card_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro v t
    exact (congrArg card (b v t)).trans (card_filter ..)
  have l : R.card*(N n/2-1)≤∑ v∈R,(values (D v)).card := by
    rw [← smul_eq_mul,← sum_const];exact sum_le_sum (fun v u => many a (h v u))
  rw [e] at l
  apply l.trans
  have b : ∑ y∈unionSet R D,(hits R D y).card ≤
      ∑ y∈unionSet R D,(q+if q<(hits R D y).card then R.card else 0) := by
    apply sum_le_sum
    intro y _
    have a : (hits R D y).card≤R.card := card_filter_le ..
    split <;> omega
  apply b.trans
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul,mul_comm q,mul_comm R.card]
  exact le_rfl
theorem common (a : 5000≤n) (l : F.h r<F.h j) (d : Ok F)
    {D : ℕ → Port n} (h : ∀ v∈R, Chosen F j r k L R z v (D v))
    {y q} (m : y∈frequent R D q) :
    y≠F.z r ∧ ∃ V⊆R,q<V.card ∧ ∃ P : ℕ × ℕ × ℕ × ℕ,
      ∀ v∈V, ∃ i∈(D v).S, i≠(D v).i ∧ Universal (StripLooseKey.amount n+1) ((D v).D i) ∧ mid (D v) i=y ∧ pattern (D v) i=P := by
  obtain ⟨u,t⟩ := mem_filter.mp m
  obtain ⟨w,b,g⟩ := mem_biUnion.mp u
  obtain ⟨o,p,e⟩ := mem_image.mp g
  have c := (mem_erase.mp (mem_filter.mp p).1).2
  have orig : y∈rest (D w) := mem_image.mpr ⟨o,(mem_filter.mp p).1,e⟩
  refine ⟨fun r => outside a d (h w b) (r ▸ orig),hits R D y,filter_subset ..,t,
    pattern (D w) o,?_⟩
  intro v f
  obtain ⟨x,s⟩ := mem_filter.mp f
  obtain ⟨i,r,j0⟩ := mem_image.mp s
  obtain ⟨ne,Y⟩ := mem_erase.mp (mem_filter.mp r).1
  exact ⟨i,Y,ne,(mem_filter.mp r).2,j0,propagate a l (h v x) (h w b) Y c (j0.trans e.symm)⟩
theorem gain (a : 2^128≤n) (l : F.h r<F.h j) (d : Ok F)
    (w : Box F j r k L R) (u : z∈L) :
    ∃ D : ℕ → Port n, (∀ v∈R, Chosen F j r k L R z v (D v)) ∧ ∀ q,
      R.card*(N n/2-1) ≤ q*(unionSet R D).card+R.card*(frequent R D q).card ∧
      ∀ y∈frequent R D q, y≠F.z r ∧ ∃ V⊆R,q<V.card ∧ ∃ P : ℕ × ℕ × ℕ × ℕ,
        ∀ v∈V, ∃ i∈(D v).S, i≠(D v).i ∧ Universal (StripLooseKey.amount n+1) ((D v).D i) ∧ mid (D v) i=y ∧ pattern (D v) i=P := by
  obtain ⟨D,h⟩ := GuardLinkFan.select w u
  exact ⟨D,h,fun q => ⟨mass a h q,fun _ m => common (by omega) l d h m⟩⟩
end

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestFanSafe.many, #[`StripLooseAll.half, `ForestCoreSync.matching, `Finset.card_image_of_injOn]),
      (`ForestFanSafe.mass, #[`ForestFanSafe.many, `Finset.sum_comm, `Finset.card_filter]),
      (`ForestFanSafe.common, #[`GuardLinkFan.outside, `GuardLinkFan.propagate]),
      (`ForestFanSafe.gain, #[`GuardLinkFan.select, `ForestFanSafe.mass, `ForestFanSafe.common])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestFanSafe
