-- Lean 4.30.0-rc2. Count first entries at any lower threshold, charging every clock once.
import IslandPortRatioRelayAfter
namespace IslandPortRatioRelayMass
open ForestGateFamily Finset Classical FloorVisits StripPreSpan StripNearTest CrossScale Clock24
open IslandPortRatioRelayFiber IslandPortRatioRelayChain IslandPortRatioDirectPack
open StripFuzzySpan
noncomputable section
variable {n b : ℕ} {V : Finset ℕ} {X Y T : ℕ → ℕ}
def tag (X Y T : ℕ → ℕ) (i : ℕ) := (Y i,T i,odds (X i) (T i))
theorem mass (l : b+g n≤height n) (p : 0<b)
    (s : ∀ i∈V,X i∈shell n) (d : ∀ i∈V,∀ j∈V,i≠j → ¬Around (X i) (X j) (tol n))
    (r : ∀ i∈V,T i≤5*height n ∧ Landing (2^b) (X i) (Y i) (T i)) :
    V.card*tol n ≤ (V.image Y).card * steps (height n)^3 * 2^(height n+3-b) := by
  let B := height n
  let A := steps B
  let S := (V.image Y) ×ˢ (range A ×ˢ range A)
  let C := fun z => V.filter fun i => tag X Y T i=z
  have u : V⊆S.biUnion C := by
    intro i I
    have e := (r i I).1
    exact mem_biUnion.mpr ⟨tag X Y T i,mem_product.mpr ⟨mem_image_of_mem Y I,mem_product.mpr
      ⟨mem_range.mpr (Nat.lt_succ_of_le e),mem_range.mpr (Nat.lt_succ_of_le
        ((ForestGateFiber.oddCount ..).trans e))⟩⟩,mem_filter.mpr ⟨I,rfl⟩⟩
  have one (z) : (C z).card*tol n≤2^(B+3-b)*A := by
    have v : C z⊆V := filter_subset ..
    have c : ((C z).card-1)*(tol n+1)≤widthE b B := by
      apply ForestStablePack.pack (z:=X)
      · intro i I j J ne
        have g := d i (v I) j (v J) ne
        unfold Around at g;omega
      intro i I j J
      obtain ⟨e,f,g⟩ := show Y i=Y j ∧ T i=T j ∧ odds (X i) (T i)=odds (X j) (T j) by
        simpa [tag] using (mem_filter.mp I).2.trans (mem_filter.mp J).2.symm
      have t := (r i (v I)).2
      rw [e,f] at t
      rw [f] at g
      have L := (r j (v J)).2
      have k := L.1
      have q : 2^(b-1)≤Y j := by
        rw [←k]
        exact (mem_Icc.mp (entry (s j (v J)) (by omega) p (by rw [k];exact L))).1
      exact (pull (r:=0) (h:=B) (show b≤B by unfold B;omega) q L t g.symm
        (Nat.lt_succ_of_le (r j (v J)).1)
        ((mem_Ioc.mp (s i (v I))).2.trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ _)))).le
    have e : tol n≤widthE b B := by
      apply le_trans _ (Nat.le_mul_of_pos_right _ (by unfold steps;omega : 0<steps B))
      unfold tol B
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have k := (Nat.mul_le_mul_right (tol n) (show (C z).card≤(C z).card-1+1 by omega))
    rw [Nat.succ_mul] at k
    have t := (Nat.mul_le_mul_left ((C z).card-1) (Nat.le_succ (tol n))).trans c
    rw [show B+3-b=B+2-b+1 by unfold B;omega,pow_succ]
    unfold widthE at *
    unfold A
    linarith only [e,k,t]
  have w := Nat.mul_le_mul_right (tol n) ((card_le_card u).trans card_biUnion_le)
  rw [sum_mul] at w
  apply (w.trans (sum_le_sum (fun z _ => one z))).trans
  rw [sum_const,smul_eq_mul]
  unfold S
  rw [card_product,card_product,card_range]
  change _≤(V.image Y).card*A^3*2^(B+3-b)
  exact le_of_eq (by ring)
#print axioms mass
end
end IslandPortRatioRelayMass
