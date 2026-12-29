import StripFanCore
import IslandPortFanDrop

namespace ForestCoreDrop
open StripFanCore StripMeetFan StripPostClock IslandPortMenuFee CrossScale Clock24 Classical
open IslandPortRealMenu IslandPortFanDrop
noncomputable section

def Drop (W d x : ℕ) : Prop :=
  ∃ i<d, run x i%2=1 ∧ limit W^2*(3*run x i+1)<x

theorem half {S : Pool} {B W r z d t a : ℕ} (l : d<limit W) (c : 12≤limit W^2)
    (p : radius W≤(fan S B W r z (d,t,a)).card) :
    let F := fan S B W r z (d,t,a)
    F.card ≤ 2*(F.filter (Drop W d)).card := by
  let F := fan S B W r z (d,t,a)
  let P := fun x => Safe (limit W^2) x d
  have b : (F.filter P).card*12 ≤ 6*F.card :=
    (Nat.mul_le_mul_left _ c).trans (fraction l p)
  have sub : F.filter (fun x => ¬P x) ⊆ F.filter (Drop W d) := by
    intro x hx
    obtain ⟨v,g⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨v,witness g⟩
  change F.card ≤ 2*(F.filter (Drop W d)).card
  have h := Finset.card_filter_add_card_filter_not (s := F) P
  have e := Finset.card_le_card sub
  omega

theorem many {S : Pool} {j y k d t : ℕ}
    (f : y<2^(j+1)) (v : y∈core S j) (s : k<j) (h : y%2^(k+1)∈core S k)
    (w : 96≤j-k) (b : j≤(j-k)^8) (z : k+1<2^(bits (j-k)))
    (l : d<limit (j-k)) (q : t<limit (j-k)) (c : 12≤limit (j-k)^2)
    (m : run y (j+1+(j-k)+d)=run (y%2^(k+1)) t) :
    let W := j-k
    let X := fun a => run a (j+1+W)
    let F := fan (core S) (k+1) W (y%2^(k+1)) (y%2^(k+1)) (d,t,odds (X y) d)
    y%2^(k+1)∈core S k ∧ X y ∈ F ∧ radius W ≤ F.card ∧ F.card ≤ 2*(F.filter (Drop W d)).card ∧
      radius W ≤ 2*((core S j).filter (fun a => a%2^(k+1)=y%2^(k+1) ∧
        X a ∈ F ∧ Drop W d (X a))).card := by
  have e := inside S (j-k) f v w b (k:=k) (u:=j) (by omega) le_rfl z
    (by rwa [Nat.mod_eq_of_lt f]) l q (by rwa [Nat.mod_eq_of_lt f])
  rw [Nat.mod_eq_of_lt f,show j+1-(j-k)=k+1 by omega] at e
  let W := j-k
  let X := fun a => run a (j+1+W)
  let F := fan (core S) (k+1) W (y%2^(k+1)) (y%2^(k+1)) (d,t,odds (X y) d)
  let A := (core S j).filter (fun a => a%2^(k+1)=y%2^(k+1) ∧ X a ∈ F ∧ Drop W d (X a))
  have u : F.filter (Drop W d) ⊆ A.image X := by
    intro x hx
    obtain ⟨g,r⟩ := Finset.mem_filter.mp hx
    have src := (Finset.mem_filter.mp g).1
    unfold sources at src
    rw [show k+1+W=j+1 by omega,Nat.add_sub_cancel] at src
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp src
    obtain ⟨ha,eq⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_image.mpr ⟨a,Finset.mem_filter.mpr ⟨ha,eq,g,r⟩,rfl⟩
  have p := half l c e.2
  exact ⟨h,e.1,e.2,p,e.2.trans (p.trans (Nat.mul_le_mul_left 2
    ((Finset.card_le_card u).trans Finset.card_image_le)))⟩

end

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestCoreDrop.half, #[`IslandPortFanDrop.fraction, `IslandPortFanDrop.witness]),
      (`ForestCoreDrop.many, #[`ForestCoreDrop.half, `StripFanCore.inside])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end ForestCoreDrop
