import SourceDensity

namespace LockBudget

def Locks (S : Finset ℕ) (i j : ℕ) :=
  ∀ x ∈ S, ∀ y ∈ S, x % 2^i = y % 2^i → x % 2^j = y % 2^j

/-- Process low bits in order, charging only the disjoint locked intervals. -/
inductive Chain (S : Finset ℕ) : ℕ → ℕ → Prop where
  | zero : Chain S 0 0
  | skip {i L : ℕ} (c : Chain S i L) : Chain S (i+1) L
  | lock {i j L : ℕ} (c : Chain S i L) (w : Locks S i j) (a : i ≤ j) :
      Chain S j (L+(j-i))

def residues (S : Finset ℕ) (i : ℕ) := S.image (fun x => x % 2^i)

theorem double (S : Finset ℕ) (i : ℕ) :
    (residues S (i+1)).card ≤ (residues S i).card * 2 := by
  let A := residues S i
  let f := fun p : ℕ × ℕ => p.1 + 2^i*p.2
  have sub : residues S (i+1) ⊆ (A ×ˢ Finset.range 2).image f := by
    intro a ha
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
    apply Finset.mem_image.mpr
    refine ⟨(x%2^i,x/2^i%2),Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hx,
      Finset.mem_range.mpr (Nat.mod_lt _ (by decide))⟩,?_⟩
    rw [pow_succ, Nat.mod_mul]
  apply (Finset.card_le_card sub).trans
  simpa only [Finset.card_product, Finset.card_range, A] using
    (Finset.card_image_le (s:=A ×ˢ Finset.range 2) (f:=f))

theorem locked {S : Finset ℕ} {i j : ℕ} (w : Locks S i j) (a : i ≤ j) :
    (residues S j).card ≤ (residues S i).card := by
  have e (x : ℕ) := Nat.mod_mod_of_dvd x (Nat.pow_dvd_pow 2 a)
  apply Finset.card_le_card_of_injOn (fun x => x % 2^i)
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image.mpr ⟨y,hy,(e y).symm⟩
  · intro x hx y hy h
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hy
    exact w u hu v hv ((e u).symm.trans (h.trans (e v)))

theorem budget {S : Finset ℕ} {H L : ℕ} (c : Chain S H L) :
    (residues S H).card * 2^L ≤ 2^H := by
  induction c with
  | zero =>
    rw [pow_zero,mul_one]
    apply Finset.card_le_one.mpr
    intro x hx y hy
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hy
    simp [Nat.mod_one]
  | @skip i L c ih =>
    apply (Nat.mul_le_mul_right _ (double S i)).trans
    rw [mul_right_comm, pow_succ 2 i]
    exact Nat.mul_le_mul_right _ ih
  | @lock i j L c w a ih =>
    apply (Nat.mul_le_mul_right _ (locked w a)).trans
    rw [pow_add, ← mul_assoc]
    exact (Nat.mul_le_mul_right _ ih).trans (by rw [← pow_add,Nat.add_sub_of_le a])

theorem bound {S : Finset ℕ} {H L : ℕ} (s : S ⊆ Finset.range (2^H))
    (c : Chain S H L) : S.card * 2^L ≤ 2^H := by
  have sub : S ⊆ residues S H := by
    intro x hx
    exact Finset.mem_image.mpr ⟨x,hx,Nat.mod_eq_of_lt (Finset.mem_range.mp (s hx))⟩
  exact (Nat.mul_le_mul_right _ (Finset.card_le_card sub)).trans (budget c)

open Lean in
run_cmd do
  for (n,deps) in #[
      (`LockBudget.double, #[`Nat.mod_mul, `Finset.card_product]),
      (`LockBudget.locked, #[`Nat.mod_mod_of_dvd, `Finset.card_le_card_of_injOn]),
      (`LockBudget.budget, #[`LockBudget.double, `LockBudget.locked]),
      (`LockBudget.bound, #[`LockBudget.budget])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end LockBudget
