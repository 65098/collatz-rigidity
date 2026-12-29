-- Lean 4.30.0-rc2. Single-column controls can retain the entire pairwise Shield.
import GuardLinkDigitControl
namespace GuardLinkDigitPack
open ForestGateFamily StripNearTest StripPoolShield StripPoolCharge StripPoolAfter StripPreSpan
open IslandPortRatioLotMask StripPoolSample Finset Classical
noncomputable section
def N (n : ℕ) := 2^(994*height n/1000)
variable {n : ℕ}
theorem fee (a : 2^128≤n) {U : Finset ℕ} (u : U.card≤N n) :
    (halo n U).card<2^(height n-4) := by
  have := (StripPoolRates.room a).1
  apply (countHalo n U).trans_lt
  apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ u)).trans_lt
  unfold N factor speed tol g
  rw [←pow_add,←pow_succ',←pow_add]
  exact Nat.pow_lt_pow_right (by decide) (by omega)

theorem pack (a : 2^128≤n) :
    ∃ Z : ℕ → ℕ,(∀ i<N n,Z i∈shell n ∧ Z i%3≠0) ∧
      ∀ i<N n,∀ j<N n,i≠j → Shield n (Z i) (Z j) := by
  let P := fun z : ℕ => z∈shell n ∧ z%3≠0
  let R := fun z v => z∈shell n → v∈shell n → Shield n z v
  let A := fun z : ℕ => ({z} : Finset ℕ)
  have pick (U : Finset ℕ) (h : U.card≤N n) :
      ∃ x,P x ∧ (A x).card≤1 ∧ ∀ y∈U,∀ z∈A x,R y z := by
    let f := fun i => 3*(2^(height n-2)+i)+1
    have inj : Function.Injective f := by intro i j e;unfold f at e;omega
    have q : ¬(range (2^(height n-4))).image f⊆halo n U := by
      intro e
      have s := card_le_card e
      rw [card_image_of_injective _ inj,card_range] at s
      exact (fee a h).not_ge s
    obtain ⟨v,m,w⟩ := not_subset.mp q
    obtain ⟨i,I,rfl⟩ := mem_image.mp m
    have H := (StripPoolRates.room a).1
    have B (k : ℕ) (b : k≤4) : 2^(height n-k)=2^(height n-4)*2^(4-k) := by
      rw [←pow_add,show height n-4+(4-k)=height n-k by omega]
    have p : P (f i) := by
      have := mem_range.mp I
      unfold P f
      rw [shell,mem_Ioc,B 1 (by decide),B 2 (by decide),
        show 2^height n=2^(height n-4)*16 by simpa using B 0 (by decide)]
      norm_num;omega
    refine ⟨f i,p,by simp [A],?_⟩
    intro y Y z Z sy sz
    have e : z=f i := mem_singleton.mp Z
    subst z
    apply StripPoolShield.lift a Y sy sz
    intro t T _ b
    apply w
    exact mem_biUnion.mpr ⟨t,T,mem_Icc.mpr ⟨Nat.sub_le_iff_le_add.mpr b.1,b.2⟩⟩
  obtain ⟨Z,p,q⟩ := ForestPoolPack.pack A P R (fun _ _ h u v => StripPoolShield.symm (h v u))
    (N n) 1 (N n) (by simp) pick
  exact ⟨Z,p,fun i I j J e => q i I j J e _ (mem_singleton_self _) _ (mem_singleton_self _)
    (p _ I).1 (p _ J).1⟩
#print axioms pack
end
end GuardLinkDigitPack
