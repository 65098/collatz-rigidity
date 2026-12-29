-- Lean 4.30.0-rc2. Keep both sides of all pairs clear of all earlier sides.
import GuardLinkBothClass
namespace GuardLinkBothShield
open ForestGateFamily StripNearTest StripPoolShield StripPoolCharge StripPoolAfter StripPreSpan
open IslandPortRatioLotMask Finset Classical GuardLinkBothClass
noncomputable section
variable {n B : ℕ}
def N (n : ℕ) := 2^(83*height n/1000)
def ends (x : ℕ) := ({x,x+1} : Finset ℕ)
theorem fee (a : 2^128≤n) {U : Finset ℕ} (u : U.card≤N n*2) :
    2*(halo n U).card+1≤2^(90*(height n-1)/1000) := by
  have h := (StripPoolRates.room a).1
  have c : (halo n U).card≤2^(90*(height n-1)/1000-2) := by
    apply (countHalo n U).trans
    apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ u)).trans
    unfold N factor speed tol g
    rw [←pow_succ,←pow_add,←pow_succ',←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have t : 2^(90*(height n-1)/1000-2)*4=2^(90*(height n-1)/1000) := by
    rw [show (4:ℕ)=2^2 by decide,←pow_add,Nat.sub_add_cancel (by omega)]
  have := Nat.two_pow_pos (90*(height n-1)/1000-2);omega

theorem thin (a : 2^128≤n) (V : Finset ℕ) (h : 2^(90*(height n-1)/1000)<V.card)
    (p : ∀ v∈V,2^(height n-1)≤v ∧ v+1≤2^height n) :
    ∃ f : ℕ → ℕ,(∀ i<N n,f i∈V ∧ ∀ x∈ends (f i),x∈shell n) ∧
      ∀ i<N n,∀ j<N n,i≠j → ∀ x∈ends (f i),∀ y∈ends (f j),Shield n x y := by
  let P := fun v => v∈V ∧ ∀ x∈ends v,x∈shell n
  let R := fun z v => z∈shell n → v∈shell n → Shield n z v
  have pick (U : Finset ℕ) (b : U.card≤N n*2) :
      ∃ v,P v ∧ (ends v).card≤2 ∧ ∀ y∈U,∀ z∈ends v,R y z := by
    let H := halo n U
    let T := insert (2^(height n-1)) (H ∪ H.image (fun x => x-1))
    have g : T.card≤2*H.card+1 := by
      apply (card_insert_le ..).trans
      rw [two_mul]
      exact Nat.add_le_add_right ((card_union_le ..).trans (Nat.add_le_add_left card_image_le _)) _
    obtain ⟨v,m,w⟩ := not_subset.mp (show ¬V⊆T from fun e => h.not_ge
      ((card_le_card e).trans (g.trans (fee a b))))
    simp only [T,mem_insert,mem_union,not_or] at w
    have c := p v m
    refine ⟨v,⟨m,?_⟩,?_,?_⟩
    · intro x X
      simp only [ends,mem_insert,mem_singleton] at X
      apply mem_Ioc.mpr;omega
    · exact (card_insert_le ..).trans (by simp)
    intro y Y z Z sy sz
    apply StripPoolShield.lift a Y sy sz
    intro t t0 _ l
    have e : z∈H := mem_biUnion.mpr ⟨t,t0,mem_Icc.mpr ⟨Nat.sub_le_iff_le_add.mpr l.1,l.2⟩⟩
    simp only [ends,mem_insert,mem_singleton] at Z
    rcases Z with eq|eq
    · exact w.2.1 (eq ▸ e)
    exact w.2.2 (mem_image.mpr ⟨z,e,by omega⟩)
  obtain ⟨f,l,q⟩ := ForestPoolPack.pack ends P R (fun _ _ h u v => StripPoolShield.symm (h v u))
    (N n) 2 (N n*2) le_rfl pick
  exact ⟨f,l,fun i I j J e x X y Y => q i I j J e x X y Y ((l i I).2 x X) ((l j J).2 y Y)⟩
#print axioms thin
end
end GuardLinkBothShield
