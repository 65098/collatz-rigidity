import ForestRectSpectrum

namespace ForestRectStep
open ForestRectSpectrum ForestDeltaError Clock24 CrossScale Finset

private theorem even (q t p : ℕ) :
    odds (2*q) (t+1)=odds q t ∧ err (2*q) (t+1) p=2*err q t p := by
  have h : run (2*q) 1=q := by simp [run,T]
  have o : odds (2*q) 1=0 := by simp [odds,run]
  unfold err
  rw [Nat.add_comm t 1,ChargeLanding.splitOdds,shifted,o,h,pow_add]
  push_cast
  exact ⟨by omega,by ring⟩

private theorem odd (q t p : ℕ) :
    odds (2*q+1) (t+1)=odds (3*q+2) t+1 ∧
    err (2*q+1) (t+1) (p+1)=2*err (3*q+2) t p+3^p := by
  have h : run (2*q+1) 1=3*q+2 := by simp only [run,T];split <;> omega
  have o : odds (2*q+1) 1=1 := by simp only [odds,run];omega
  unfold err
  rw [Nat.add_comm t 1,ChargeLanding.splitOdds,shifted,o,h,pow_add,pow_succ]
  push_cast
  exact ⟨by omega,by ring⟩

private theorem reach (x t : ℕ) : ∃ q a : ℕ, 3*q+2=x+2^t*a := by
  have cop := (by decide : Nat.Coprime 3 2).pow_right t
  have h : 2^t%3≠0 := by
    intro eq
    have e := cop.gcd_eq_one
    rw [Nat.gcd_eq_left (Nat.dvd_of_mod_eq_zero eq)] at e
    omega
  have pick : ∃ a : ℕ, (x+2^t*a)%3=2 := by
    by_cases z : x%3=2
    · exact ⟨0,by simpa⟩
    by_cases v : (x+2^t)%3=2
    · exact ⟨1,by simpa⟩
    refine ⟨2,?_⟩
    rcases show x%3=0 ∨ x%3=1 by omega with t0|t1 <;>
      rcases show 2^t%3=1 ∨ 2^t%3=2 by omega with a|b <;> omega
  obtain ⟨a,g⟩ := pick
  exact ⟨(x+2^t*a)/3,a,by omega⟩

theorem step (t p:ℕ) : spec (t+1) (p+1) =
    ((spec t (p+1)).image (fun v=>2*v)) ∪ ((spec t p).image (fun v=>2*v+3^(p:ℕ))) := by
  ext v
  constructor
  · intro I
    obtain ⟨x,X,rfl⟩ := mem_image.mp I
    have o := (mem_filter.mp X).2
    rcases show (∃ q,x=2*q) ∨ (∃ q,x=2*q+1) by
      by_cases z : x%2=0
      · exact Or.inl ⟨x/2,by omega⟩
      exact Or.inr ⟨x/2,by omega⟩ with ⟨q,rfl⟩|⟨q,rfl⟩
    · obtain ⟨a,b⟩ := even q t (p+1)
      exact mem_union_left _ (mem_image.mpr ⟨_,hit (a.symm.trans o),b.symm⟩)
    · obtain ⟨a,b⟩ := odd q t p
      exact mem_union_right _ (mem_image.mpr ⟨_,hit (Nat.succ.inj (a.symm.trans o)),b.symm⟩)
  intro I
  rcases mem_union.mp I with C|C
  · obtain ⟨_,Y,rfl⟩ := mem_image.mp C
    obtain ⟨x,X,rfl⟩ := mem_image.mp Y
    obtain ⟨a,b⟩ := even x t (p+1)
    rw [←b]
    exact hit (a.trans (mem_filter.mp X).2)
  · obtain ⟨_,Y,rfl⟩ := mem_image.mp C
    obtain ⟨x,X,rfl⟩ := mem_image.mp Y
    obtain ⟨q,a,e⟩ := reach x t
    obtain ⟨o,b⟩ := odd q t p
    have h := DeepFork.shadow x a t
    have l := (mem_filter.mp X).2
    have g : err (3*q+2) t p=err x t p := by
      unfold err
      rw [e,h.2,l]
      push_cast
      ring
    rw [←g,←b]
    rw [e,h.1,l] at o
    exact hit o

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestRectStep.step, #[`ForestRectSpectrum.hit,`DeepFork.shadow,``even,``odd,``reach])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestRectStep
