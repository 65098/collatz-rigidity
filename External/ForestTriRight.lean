import StripTriNetwork
import ForestTriDisjoint

namespace ForestTriRight
open ForestLateTable GuardDualTable StripTriNetwork StripTriGraph StripTriStamp
open StripGateBridge StripBucketJoint Finset Classical StripGatePixel StripGateClock
variable {n : ℕ}

theorem read {h m k : ℕ} {c : Code} {e : ℕ × ℕ}
    (a : 5000≤n) (b : k<m) (v : Actual n h m k c e) :
    c.2 % 2^(precision n-(m-k)) = V k (precision n) c.1.2.2 e.2 / 2^(m-k) := by
  obtain ⟨F,j,r,t,s,rfl,rfl,rfl,rfl,rfl⟩ := v
  dsimp only [StripTriGraph.code]
  rw [(recover a (ok s) t).2, overlap a (ok s) b]

open GuardPackShape in
theorem high {F : Data n} (a : 5000≤n) (s : Ok F) {r k} (b : F.h k<F.h r) :
    hi F r / 2^(precision n-(F.h r-F.h k)) =
    (GuardDualStrip.hi F % 2^(F.h r+1-base n)) / 2^(F.h k+1-base n) := by
  obtain ⟨w,t,_⟩ := tune a (s.2 r).1
  have p := (s.2 r).1.2
  have q := (s.2 k).1.1
  unfold valid span at w
  unfold hi digit
  rw [Nat.div_div_eq_div_mul, ← pow_add,
    show F.h r+1-precision n+(precision n-(F.h r-F.h k))=F.h k+1 by omega,
    GuardDualStrip.split s, GuardDualStrip.add,
    show 2^(F.h k+1)=2^base n*2^(F.h k+1-base n) by
      rw [← pow_add, Nat.add_sub_of_le (by unfold base; omega)],
    ← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
    Nat.div_eq_of_lt (show GuardDualStrip.low F < 2^base n from Nat.mod_lt _ (Nat.two_pow_pos _)),zero_add]

theorem disjoint {S : Finset ℕ} {D : ℕ → Data n} (a : 5000≤n) (g : live S D)
    {i l} (u : i∈S) (v : l∈S) (ne : i≠l) {j r k : Fin (n+1)}
    (b : (D i).h k<(D i).h r) (_c : (D i).h r<(D i).h j) :
    Disjoint ((slice (D i) j r k).image Prod.snd) ((slice (D l) j r k).image Prod.snd) := by
  apply disjoint_left.mpr
  intro e x y
  obtain ⟨p,h,rfl⟩ := mem_image.mp x
  obtain ⟨q,z,w⟩ := mem_image.mp y
  have act (F : Data n) (e) (p : e∈slice F j r k) :
      Actual n (F.h j) (F.h r) (F.h k) (StripTriGraph.code F j r k) e :=
    (mem_filter.mp (mem_filter.mp p).1).2
  have d := g.1.1
  have t := d.1.1.1.1.2.1 i u l v
  have B := b
  rw [(t k).1,(t r).1] at B
  have f := read a b (act _ _ h)
  have m := read a B (act _ _ z)
  dsimp only [StripTriGraph.code] at f m
  rw [d.2.2.1 i u l v k,(t k).1,(t r).1,← w] at f
  have e := high a (ok (source d u)) b
  rw [(t k).1,(t r).1,(d.1.1.1.2 i u l v).1] at e
  have E := e.trans (high a (ok (source d v)) B).symm
  apply ne
  apply inject a d r u v
  let L := 2^(precision n-((D l).h r-(D l).h k))
  change hi (D i) r = hi (D l) r
  exact (Nat.mod_add_div _ L).symm.trans ((congrArg₂ Nat.add (f.trans m.symm)
    (congrArg (L * ·) E)).trans (Nat.mod_add_div _ L))

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestTriRight.read, #[`StripTriStamp.recover,`StripTriGraph.overlap]),
      (`ForestTriRight.high, #[`StripGateBridge.tune,`GuardDualStrip.split]),
      (`ForestTriRight.disjoint, #[`ForestTriRight.read,`ForestTriRight.high,
          `ForestLateTable.inject,`Nat.mod_add_div])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end ForestTriRight
