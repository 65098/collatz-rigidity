import ForestLateSelect
import ForestLateSize
import ForestTriUnique
import StripTriCost

namespace ForestLateTriple
open GuardDualTable ForestLateTable StripTriGraph StripTriCost ForestGateFamily
open GateTest Finset Classical Filter
variable {n : ℕ} {S : Finset ℕ} {D : ℕ → Data n}

noncomputable def slice (F : Data n) (j r k : Fin (n+1)) :=
  core n (F.h j) (F.h r) (F.h k) (code F j r k)

def Linked (F : Data n) := ∀ j r k, F.h k<F.h r → F.h r<F.h j →
  (F.z j,F.v k)∈slice F j r k

theorem link (a : 2^128≤n) (g : Kept S D) {i : ℕ} (u : i∈S)
    (avoid : ∀ j, X (D i) j ∉ StripGateAvoid.loss drop ((D i).h j)) :
    Linked (D i) := by
  intro j r k b l
  have d := ok (source g u)
  obtain ⟨p,s,f,_⟩ := d.2 j
  obtain ⟨q,t,_,z,_⟩ := d.2 k
  have lt := b.trans l
  have e : prefixAt (X (D i) j) ((D i).h k) = X (D i) k :=
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (Nat.succ_le_succ lt.le))
  have ge : 5000≤n := by omega
  apply inside (avoid j) ge p q l b _ (belongs ge d j r k)
  · exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le f.2.1),
      mem_range.mpr (Nat.lt_succ_of_le z.2.1)⟩,actual g u j r k⟩
  exact ⟨s,by rw [e];exact t,_,_,f,by rw [e];exact z⟩

theorem forced (bad : ∃ x,0<x ∧ ¬Converges x) :
    ∃ᶠ n in atTop, ∃ (S : Finset ℕ) (D : ℕ → Data n), Kept S D ∧
      (∀ i∈S, GuardDualLift.Long (D i) ∧ Linked (D i)) ∧ 2^(97*height n/100) ≤ S.card := by
  apply ((ForestLateSelect.forced _ (StripGateAvoid.paid safe) bad).and_eventually
    (eventually_ge_atTop (2^128))).mono
  rintro n ⟨⟨S,D,g,f,v⟩,a⟩
  exact ⟨S,D,g,fun i u => ⟨(f i u).1,link a g u (f i u).2⟩,ForestLateSize.rows a v⟩

theorem outside (a : 5000≤n) (g : Kept S D) {i : ℕ} (u : i∈S)
    (j r k : Fin (n+1)) {e : ℕ × ℕ} (ne : e≠((D i).z j,(D i).v k)) :
    ¬ForestTriUnique.Inside S D ((D i).h j) ((D i).h r) ((D i).h k) (code (D i) j r k) e := by
  rintro ⟨m,w,x,y,z,b,c,d,t,rfl⟩
  exact ne (ForestTriUnique.edge a g.1 w u b c d t)

theorem degrees {F : Data n} (g : Linked F) {j r k : Fin (n+1)}
    (b : F.h k<F.h r) (l : F.h r<F.h j) :
    lim n (F.h j) (F.h r-F.h k) <
      (StripGateCore.row (slice F j r k) Prod.fst (F.z j,F.v k)).card ∧
    lim n (F.h j) (F.h j-F.h r) <
      (StripGateCore.row (slice F j r k) Prod.snd (F.z j,F.v k)).card :=
  (StripTriCost.spec n (F.h j) (F.h r) (F.h k) (code F j r k)).2.1 _ (g j r k b l)

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestLateTriple.link, #[`StripTriCost.inside,`StripTriGraph.belongs,`ForestLateTable.actual]),
      (`ForestLateTriple.forced, #[`ForestLateSelect.forced,`StripGateAvoid.paid,
        `StripTriCost.safe,`ForestLateTriple.link,`ForestLateSize.rows]),
      (`ForestLateTriple.outside, #[`ForestTriUnique.edge]),
      (`ForestLateTriple.degrees, #[`StripTriCost.spec,`ForestLateTriple.Linked])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end ForestLateTriple
