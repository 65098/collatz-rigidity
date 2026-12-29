import ForestMixedPrefix
namespace ForestMixedIso
open ForestRadixResult Finset ForestRadixLift Clock24 CrossScale

-- The two-level injection argument is adapted from ForestRadixIso.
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

theorem transfer {A : Finset ℕ} {X : ℕ → ℕ} {i k r : ℕ}
    (I : i∈A) (e : ∀ j∈A,X j%2^r=X i%2^r) (h : Three A X i k) :
    Three A (fun j => run (X j) r) i (odds (X i) r+k) := by
  let z := X i%2^r
  let Y := fun j => run (X j) r
  let q := odds (X i) r
  have base (j) (p : j∈A) : X j=z+2^r*(X j/2^r) := by
    unfold z
    rw [←e j p,Nat.mod_add_div]
  have O : q=odds z r := by
    unfold q
    exact (base i I ▸ (DeepFork.shadow z (X i/2^r) r).1)
  have shift (j) (p : j∈A) : Y j=run z r+3^q*(X j/2^r) := by
    unfold Y
    rw [O]
    exact (congrArg (fun x => run x r) (base j p)).trans (DeepFork.shadow ..).2
  have eq (d u : ℕ) (p : u∈A) (v : ℕ) (t : v∈A) :
      X u%3^d=X v%3^d ↔ Y u%3^(q+d)=Y v%3^(q+d) := by
    rw [shift u p,shift v t,pow_add]
    conv_lhs => rw [base u p,base v t]
    constructor
    · intro a
      have s := Nat.ModEq.add_left_cancel (Nat.ModEq.refl z)
        (show Nat.ModEq (3^d) (z+2^r*(X u/2^r)) (z+2^r*(X v/2^r)) from a)
      have b := Nat.ModEq.cancel_left_of_coprime
        (Nat.Coprime.pow d r (by decide : Nat.Coprime 3 2)) s
      exact (b.mul_left' (3^q)).add_left _
    intro a
    have s := Nat.ModEq.add_left_cancel (Nat.ModEq.refl (run z r))
      (show Nat.ModEq (3^q*3^d) (run z r+3^q*(X u/2^r)) (run z r+3^q*(X v/2^r)) from a)
    unfold Nat.ModEq at s
    rw [Nat.mul_mod_mul_left,Nat.mul_mod_mul_left] at s
    have b : Nat.ModEq (3^d) (X u/2^r) (X v/2^r) := Nat.eq_of_mul_eq_mul_left (by positivity) s
    exact (b.mul_left (2^r)).add_left z
  have c : (kids A X k (X i%3^k)).card=3 := by
    by_contra ne
    obtain ⟨d,l,w⟩ := (ForestRadixPath.incomplete ..).mp ne
    obtain ⟨j,p,g⟩ := h d l
    exact w j p g
  have b : (kids A Y (q+k) (Y i%3^(q+k))).card=3 :=
    le_antisymm (cap ..) (c.ge.trans (inject (fun u p => (eq k u p i I).mp)
      (fun u p v t => (eq (k+1) u p v t).mpr)))
  exact ForestRadixLift.complete b

open Lean in
run_cmd do
  let n := `ForestMixedIso.transfer
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext,`Classical.choice,`Quot.sound].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in #[`DeepFork.shadow,`ForestRadixPath.incomplete,`ForestRadixLift.complete,``inject] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"
end ForestMixedIso
