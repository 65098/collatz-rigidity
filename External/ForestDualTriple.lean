import ForestDualSelect3
import ForestDualWitness

namespace ForestDualTriple
open ForestDualGate ForestDualPacking ForestDualWide ForestDualWitness ForestDualRight
open ForestGatePacking IslandPortGateDest StripGatePixel Finset Filter GateTest Classical
noncomputable section

def price (n : ℕ) := 1+(6*(n+2)^6+1)*2*4
def groups (n : ℕ) := tight n / price n
def block (n : ℕ) (W : Finset ℕ) :=
  near (keys (bits n) (W ×ˢ range (6*(n+2)^6+1)))

theorem budget {n : ℕ} {F W : Finset ℕ} (f : F.card ≤ groups n*(n+1))
    (w : W.card ≤ groups n*(n+1)) : (F ∪ block n W).card ≤ cap n := by
  let Z := W ×ˢ range (6*(n+2)^6+1)
  have e : Z.card=W.card*(6*(n+2)^6+1) := by simp [Z]
  have c := (ForestDualRight.size (keys (bits n) Z)).trans
    (Nat.mul_le_mul_right 4 (keySize (bits n) Z))
  rw [e] at c
  apply (card_union_le ..).trans
  apply (Nat.add_le_add f (c.trans (Nat.mul_le_mul_right 4
    (Nat.mul_le_mul_right 2 (Nat.mul_le_mul_right _ w))))).trans
  calc
    _ = groups n*price n*(n+1) := by unfold price; ring
    _ ≤ cap n := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)

def row (n : ℕ) (T E V : Finset ℕ) :=
  T⊆candidates n ∧ stamped n T E ∧ (∀ z∈T, ready n z) ∧ Witness n T E V

def Triple (n R : ℕ) :=
  ∃ f g k : ℕ → Finset ℕ, (∀ i<R, (f i).card=n+1 ∧ (g i).card=n+1 ∧
    (k i).card≤n+1 ∧ row n (f i) (g i) (k i)) ∧
    ∀ i<R, ∀ j<R, i≠j → Disjoint ((f i).image (dest n)) ((f j).image (dest n)) ∧
      Disjoint (g i) (g j) ∧ Disjoint (k i) (k j)

theorem forced (bad : ∃ x, 0<x ∧ ¬Converges x) :
    ∃ᶠ n in atTop, Triple n (groups n) := by
  apply ((ForestDualWide.forced bad).and_eventually (eventually_ge_atTop (2^128))).mono
  rintro n ⟨h,a⟩
  apply ForestDualSelect3.select n _ (dest n) (row n)
  intro Z F W d f w
  have b : Z.card≤cap n := d.trans (Nat.mul_le_mul_right _ (Nat.div_le_self _ _))
  obtain ⟨T,E,s,l,q,r,t,u,e⟩ := chooseOne a (h Z (F ∪ block n W) b (budget f w))
  obtain ⟨V,c,y,m⟩ := realize a u
  refine ⟨T,E,V,l,q,c,r,?_,?_,s,u,e,y⟩
  · exact disjoint_left.mpr fun _ p g => disjoint_left.mp t p (mem_union_left _ g)
  apply disjoint_left.mpr
  intro v j k
  obtain ⟨p,i,g⟩ := m v j
  exact disjoint_left.mp t i (mem_union_right _ (locate a g k))

theorem forget {n R : ℕ} (b : Triple n R) : Packed n R := by
  obtain ⟨f,g,k,h,d⟩ := b
  refine ⟨f,g,?_,fun i u j v e => ⟨(d i u j v e).1,(d i u j v e).2.1⟩⟩
  intro i l
  obtain ⟨t,r,_,s,m,q,_⟩ := h i l
  exact ⟨s,t,r,m,q⟩

end

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestDualTriple.budget, #[`ForestDualRight.size,`StripGatePixel.keySize,`Nat.div_mul_le_self]),
      (`ForestDualTriple.forced, #[`ForestDualSelect3.select,`ForestDualWide.forced,
        `ForestDualPacking.chooseOne,`ForestDualTriple.budget,`ForestDualWitness.realize,
        `ForestDualRight.locate]),
      (`ForestDualTriple.forget, #[`ForestDualTriple.Triple,`ForestDualPacking.Packed])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end ForestDualTriple
