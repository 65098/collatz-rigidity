import IslandPortDigitAfter

namespace ForestGatePaths
open IslandPortDigitGate IslandPortDigitAfter StripGateClock FloorVisits CrossScale Finset Classical

theorem size {n j : ℕ} (a : 20≤n) (l : (n+1)^6+1≤j) (u : j≤(n+2)^6) :
    1000000≤j ∧ gap j+2≤j/40 ∧ j/20≤(n+1)^6/10 ∧ (n+1)^6/10≤j/10 ∧
    11*clock j+(n+1)^6/100≤(n+1)^6/10 := by
  have h : 1000000≤j := by
    have := Nat.pow_le_pow_left (by omega : 21≤n+1) 6
    omega
  have c : 4*j ≤ 7*(n+1)^6 := by
    have t := Nat.pow_le_pow_left (show 20*(n+2) ≤ 21*(n+1) by omega) 6
    rw [mul_pow,mul_pow] at t
    omega
  have t := wide h
  have v : gap j ≤ clock j := (Nat.log2_lt (by omega : 6*j≠0)).mpr ((show 6*j≤7*j by omega).trans_lt Nat.lt_log2_self)
  omega

theorem single {n j x : ℕ} (a : 20≤n) (l : (n+1)^6+1≤j) (u : j≤(n+2)^6)
    (s : x∈pool j) :
    ∃ m z, Landing (2^((n+1)^6/10)) x z m ∧ 0<m ∧ m≤6*j := by
  obtain ⟨h,e,b,v,_⟩ := size a l u
  have r := (mem_sdiff.mp s).1
  obtain ⟨m,z,p,w,_⟩ := work h e b v r
  refine ⟨m,z,p,?_,w⟩
  have t := (mem_filter.mp (mem_filter.mp (mem_filter.mp r).1).1).2.1
  by_contra! f
  have c := p.1.trans_le p.2.1
  rw [Nat.eq_zero_of_le_zero f,run] at c
  exact (Nat.pow_lt_pow_right (by decide : 1<2) (show (n+1)^6/10<j by omega)).not_ge (t.trans c)

theorem time {B x z z' m t : ℕ} (p : Landing B x z m) (q : Landing B x z' t) : m=t := by
  rcases lt_trichotomy m t with a|a|a
  · exact False.elim ((q.2.2 m a).not_ge (p.1.trans_le p.2.1))
  · exact a
  exact False.elim ((p.2.2 t a).not_ge (q.1.trans_le q.2.1))

theorem apart {n j k y z z' m t : ℕ} (a : 20≤n) (l : (n+1)^6+1≤k) (u : j≤(n+2)^6)
    (e : k<j) (p : y%2^(j+1)∈pool j) (q : y%2^(k+1)∈pool k)
    (f : Landing (2^((n+1)^6/10)) (y%2^(j+1)) z m)
    (g : Landing (2^((n+1)^6/10)) (y%2^(k+1)) z' t) :
    ∀ i≤m+(n+1)^6/100, ∀ s≤t+(n+1)^6/100, run (y%2^(j+1)) i ≠ run (y%2^(k+1)) s := by
  obtain ⟨h,_,_,_,v⟩ := size a (l.trans e.le) u
  obtain ⟨m',_,f',r⟩ := single a (l.trans e.le) u p
  obtain ⟨t',_,g',w⟩ := single a l (e.le.trans u) q
  rw [← time f f'] at r
  rw [← time g g'] at w
  have d := Nat.mod_mod_of_dvd y (Nat.pow_dvd_pow 2 (by omega : k+1≤j+1))
  simpa only [d] using after p e h v (by omega) f (show Landing _ _ z' t by rwa [d]) r w

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestGatePaths.size, #[`IslandPortDigitAfter.wide]),
      (`ForestGatePaths.time, #[`FloorVisits.Landing]),
      (`ForestGatePaths.single, #[`ForestGatePaths.size,`StripGateClock.work]),
      (`ForestGatePaths.apart, #[`ForestGatePaths.single,`ForestGatePaths.time,
        `IslandPortDigitAfter.after])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end ForestGatePaths
