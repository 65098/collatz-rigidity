import ForestOddDistance
import ForestOddBall
namespace ForestOddMask
open Finset ForestOddRank Clock24 CrossScale

noncomputable def code (a Z t q x i : ℕ) :=
  if Z<3*2^a*(3^(q-1-i)*stamp x t i) then stamp x t i else 0

noncomputable def changed (a Z t q x y : ℕ) :=
  (range q).filter fun i => code a Z t q x i ≠ code a Z t q y i

private theorem sorted {A : Finset ℕ} {f g : ℕ → ℕ}
    (u : StrictMonoOn f (A : Set ℕ)) (v : StrictMonoOn g (A : Set ℕ))
    (e : A.image f=A.image g) : ∀ i∈A,f i=g i := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro p
    have le (f g : ℕ → ℕ) (u : StrictMonoOn f (A : Set ℕ))
        (v : StrictMonoOn g (A : Set ℕ)) (e : A.image f=A.image g)
        (a : ∀ j < i,j∈A → f j=g j) : f i≤g i := by
      have z : g i∈A.image f := e.symm ▸ mem_image_of_mem g p
      obtain ⟨j,q,w⟩ := mem_image.mp z
      rw [←w]
      rcases lt_or_ge j i with l|l
      · exact ((v q p l).ne ((a j l q).symm.trans w)).elim
      exact u.monotoneOn p q l
    exact le_antisymm (le f g u v e ih) (le g f v u e.symm (fun j l q => (ih j l q).symm))

theorem encode {a Z t q x : ℕ} {S : Finset ℕ} (Y : ∀ y∈S,odds y t=q)
    (inj : ∀ y∈S,∀ z∈S,(∀ i<q,code a Z t q y i=code a Z t q z i) → y=z)
    (d : ℕ) (small : ∀ y∈S,(changed a Z t q x y).card≤d) :
    S.card ≤ (ForestOddBall.small q d).card*(ForestOddBall.small t d).card := by
  classical
  let C := changed a Z t q x
  have sub (y) : C y⊆range q := filter_subset ..
  have ex (y) (p : y∈S) (i) (u : i∈C y) :=
    ForestOddRank.value (x:=y) (t:=t) ((mem_range.mp (sub y u)).trans_eq (Y y p).symm)
  choose! T h using ex
  have mono (y) (p : y∈S) : StrictMonoOn (T y) (C y : Set ℕ) := by
    intro i I j J l
    by_contra! le
    obtain ⟨v,w⟩ := Nat.exists_eq_add_of_le le
    have a := (h y p i I).2.1
    have b := (h y p j J).2.1
    rw [w,ChargeLanding.splitOdds] at a
    omega
  rw [←card_product]
  apply card_le_card_of_injOn (fun y => (C y,(C y).image (T y)))
  · intro y p
    refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr (sub y),small y p⟩,
      mem_filter.mpr ⟨mem_powerset.mpr ?_,card_image_le.trans (small y p)⟩⟩
    exact image_subset_iff.mpr fun i I => mem_range.mpr (h y p i I).1
  intro y p z r e
  obtain ⟨c,w⟩ := Prod.mk.inj e
  have m := mono z r
  rw [←c] at m w
  apply inj y p z r
  intro i l
  by_cases u : i∈C y
  · have g := (h y p i u).2.2.2
    rw [sorted (mono y p) m w i u,←(h z r i (c ▸ u)).2.2.2] at g
    unfold code
    rw [g]
  have v : i∉C z := c ▸ u
  have b (j) (f : i∉C j) : code a Z t q x i=code a Z t q j i :=
    by_contra fun ne => f (mem_filter.mpr ⟨mem_range.mpr l,ne⟩)
  exact (b y u).symm.trans (b z v)

open Lean in
run_cmd do
  let n := `ForestOddMask.encode
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext,`Classical.choice,`Quot.sound].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in #[`ForestOddRank.value,``sorted,`Finset.card_le_card_of_injOn] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"
end ForestOddMask
