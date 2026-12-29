import ForestRadixPath
namespace ForestRadixIso
open Finset ForestRadixLift

private theorem inject {S : Finset ℕ} {X Y : ℕ → ℕ} {i k l : ℕ}
    (low : ∀ u∈S,X u%3^k=X i%3^k → Y u%3^l=Y i%3^l)
    (high : ∀ u∈S,∀ v∈S,Y u%3^(l+1)=Y v%3^(l+1) → X u%3^(k+1)=X v%3^(k+1)) :
    (kids S X k (X i%3^k)).card ≤ (kids S Y l (Y i%3^l)).card := by
  have rep (x) (p : x∈kids S X k (X i%3^k)) : ∃ u∈S,X u%3^(k+1)=x :=
    mem_image.mp (mem_filter.mp p).1
  choose! f hf e using rep
  apply card_le_card_of_injOn (fun x => Y (f x)%3^(l+1))
  · intro x hx
    refine mem_filter.mpr ⟨mem_image.mpr ⟨f x,hf x hx,rfl⟩,?_⟩
    rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow 3 (Nat.le_succ l))]
    apply low _ (hf x hx)
    have t := (mem_filter.mp hx).2
    rw [←e x hx,Nat.mod_mod_of_dvd _ (pow_dvd_pow 3 (Nat.le_succ k))] at t
    exact t
  intro x hx y hy eq
  exact (e x hx).symm.trans ((high _ (hf x hx) _ (hf y hy) eq).trans (e y hy))

theorem transfer {S : Finset ℕ} {X Y : ℕ → ℕ} {q : ℕ}
    (h : ∀ i∈S,∀ j∈S,Y i+3^q*X i=Y j+3^q*X j) {i : ℕ} (I : i∈S) (k : ℕ) :
    (kids S X k (X i%3^k)).card=(kids S Y (q+k) (Y i%3^(q+k))).card := by
  have eq (d u : ℕ) (p : u∈S) (v : ℕ) (r : v∈S) :
      X u%3^d=X v%3^d ↔ Y u%3^(q+d)=Y v%3^(q+d) := by
    rw [pow_add]
    have s : Nat.ModEq (3^q*3^d) (Y u+3^q*X u) (Y v+3^q*X v) :=
      congrArg (fun x => x%(3^q*3^d)) (h u p v r)
    constructor
    · intro a
      exact Nat.ModEq.add_right_cancel (Nat.ModEq.mul_left' (3^q)
        (show Nat.ModEq (3^d) (X u) (X v) from a)) s
    intro b
    have t := Nat.ModEq.add_left_cancel (show Nat.ModEq (3^q*3^d) (Y u) (Y v) from b) s
    unfold Nat.ModEq at t
    rw [Nat.mul_mod_mul_left,Nat.mul_mod_mul_left] at t
    exact Nat.eq_of_mul_eq_mul_left (by positivity) t
  exact le_antisymm
    (inject (fun u p => (eq k u p i I).mp) (fun u p v r => (eq (k+1) u p v r).mpr))
    (inject (fun u p => (eq k u p i I).mpr) (fun u p v r => (eq (k+1) u p v r).mp))

open Lean in
run_cmd do
  let n := `ForestRadixIso.transfer
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext,`Classical.choice,`Quot.sound].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in #[``inject,`Nat.ModEq.add_left_cancel,`Nat.ModEq.add_right_cancel] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"
end ForestRadixIso
