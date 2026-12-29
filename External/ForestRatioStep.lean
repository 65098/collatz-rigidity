import ForestJumpFiber
namespace ForestRatioStep
open Finset

theorem step (S : Finset ℕ) (X Y : ℕ → ℤ) (u v : ℤ) (R P : ℕ) (pos : 0<R*P)
    (b : 0<v) (d : (P:ℤ)∣v) (h : ∀ i∈S,∀ j∈S, ((R*P:ℕ):ℤ)∣X i-X j)
    (g : ∀ i∈S,(R:ℤ)∣Y i) (e : ∀ i∈S, |v*Y i-u*X i|<v) :
    (S.image (fun i => v*Y i-u*X i)).card ≤ (2*v.toNat-2)/(R*P)+1 := by
  rcases S.eq_empty_or_nonempty with z|ne
  · simp [z]
  obtain ⟨k,hk⟩ := ne
  let f i := v*Y i-u*X i
  let T := (S.image f).image (fun x => (x+v).toNat)
  let w (i : ℕ) := (i:ℤ)-v
  have inv (x) (p : x∈S.image f) : w ((x+v).toNat)=x := by
    obtain ⟨i,t,rfl⟩ := mem_image.mp p
    have := abs_lt.mp (e i t)
    unfold w f
    omega
  have eq : T.card = (S.image f).card := by
    apply card_image_of_injOn
    intro x p y q z
    exact (inv x p).symm.trans ((congrArg w z).trans (inv y q))
  have get (x) (p : x∈T) : ∃ i∈S,w x=f i := by
    obtain ⟨z,t,rfl⟩ := mem_image.mp p
    rw [inv z t]
    obtain ⟨i,p,e⟩ := mem_image.mp t
    exact ⟨i,p,e.symm⟩
  change (S.image f).card ≤ _
  rw [←eq]
  apply ForestJumpFiber.cap T w (f k) pos
  · intro x p
    obtain ⟨i,t,rfl'⟩ := get x p
    rw [rfl']
    unfold f
    rw [sub_sub_sub_comm,←mul_sub,←mul_sub]
    apply dvd_sub _ (dvd_mul_of_dvd_right (h i t k hk) u)
    rw [Nat.cast_mul,mul_comm v]
    exact mul_dvd_mul (dvd_sub (g i t) (g k hk)) d
  intro x p y q ne
  constructor
  · unfold w;omega
  obtain ⟨i,t,a⟩ := get x p
  obtain ⟨j,s,c⟩ := get y q
  rw [a,c,abs_le]
  unfold f
  have := abs_lt.mp (e i t)
  have := abs_lt.mp (e j s)
  omega

open Lean in
run_cmd do
  let n := `ForestRatioStep.step
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext,`Classical.choice,`Quot.sound].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in #[`ForestJumpFiber.cap,`Finset.card_image_of_injOn] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"
end ForestRatioStep
