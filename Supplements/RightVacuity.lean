import StripRelayBlock
namespace RightVacuity
open ForestGateFamily StripRelayBlock StripRelayClock StripCoupledWide StripNearTest Finset

theorem impossible (n j : ℕ) : height n ≠ 40000*j+1 := by
  have a : ∀ t : Fin 32, (t.val^6)%32=0 ∨ (t.val^6)%8=1 := by decide
  have b : ∀ t : Fin 5, (t.val^6)%5≠2 := by decide
  have z := a ⟨(n+1)%32,Nat.mod_lt _ (by decide)⟩
  have w := b ⟨(n+1)%5,Nat.mod_lt _ (by decide)⟩
  change ((n+1)%32)^6%32=0 ∨ ((n+1)%32)^6%8=1 at z
  change ((n+1)%5)^6%5≠2 at w
  rw [←Nat.pow_mod] at w
  have d : ((n+1)%32)^6%8=(n+1)^6%8 := by
    rw [Nat.pow_mod, Nat.mod_mod_of_dvd _ (by decide : 8∣32),←Nat.pow_mod]
  rw [d,←Nat.pow_mod] at z
  unfold height
  omega

theorem exclude {n z r : ℕ} (a : 2^128≤n) (p : width n≤r) (e : 2^r∣z) :
    ¬Ready n z := by
  intro g
  exact noFreeze a g (t:=0) (by omega) p (Nat.mod_eq_zero_of_dvd e)

theorem allRows {n j x : ℕ} (a : 2^128≤n) (p : 0<j) (q : x<2^(39996*j)) :
    ¬Ready n (X j x) := by
  intro g
  have l : 2^(height n-1)<X j x := (mem_Ioc.mp g.1).1
  have v := (init (by decide : 0≤1) q).2.1
  rw [Nat.add_zero,←mul_two,←pow_succ] at v
  have e := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (l.trans_le v)
  have := tiny a
  exact exclude a (by omega : width n≤4*j)
    (dvd_add (Nat.pow_dvd_pow 2 (by omega : 4*j≤40000*j)) (dvd_mul_right ..)) g

theorem nonemptyScreen {n : ℕ} (a : 2^128≤n) :
    ∃ z∈shell n, 2^(width n)∣z ∧ ¬Ready n z := by
  have t := tiny a
  have u := positive n
  have d : 2^(width n) ∣ 2^height n := Nat.pow_dvd_pow _ (by omega)
  exact ⟨2^height n,mem_Ioc.mpr ⟨Nat.pow_lt_pow_right (by decide) (by omega),le_rfl⟩,d,
    exclude a le_rfl d⟩
#print axioms impossible
#print axioms exclude
#print axioms allRows
#print axioms nonemptyScreen
end RightVacuity
