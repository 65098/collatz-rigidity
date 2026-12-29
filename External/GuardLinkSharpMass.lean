-- Lean 4.30.0-rc2. Group all late words by their true entry states, then charge fibers.
import GuardLinkSharpBall
namespace GuardLinkSharpMass
open ForestGateFamily Finset Classical GuardDualTable GuardDualSlope
open IslandPortRatioDirectPack IslandPortRatioFutureAvoid Clock24 CrossScale
open GuardLinkSharpBall
noncomputable section
variable {n : ℕ} {D : ℕ → Data n}
def cost (n : ℕ) := 2^(18*height n/10000000)*2^(201490*height n/1000000)
def state (D : ℕ → Data n) (j : Fin (n+1) × Bool) (i : ℕ) :=
  run (out (D i) j.1 j.2) (start n)
theorem mass (a : 2^128≤n) (p : Pool D) (r : ∀ i<sizeN n,Stable (D i))
    {V : Finset ℕ} (s : V⊆range (sizeN n)) (j : Fin (n+1) × Bool)
    (e : ∀ i∈V,∀ k∈V,
      run (out (D i) j.1 j.2) (height n)=run (out (D k) j.1 j.2) (height n) ∧
      odds (out (D i) j.1 j.2) (height n)=odds (out (D k) j.1 j.2) (height n)) (x : ℕ) :
    (V.filter fun i => near n x (state D j i)).card≤cost n := by
  let F := state D j
  let S := V.filter fun i => near n x (F i)
  let W := S.image F
  have sub : S⊆V := filter_subset ..
  have h : W.card≤2^(18*height n/10000000) := by
    apply few a W x
    · intro y Y
      obtain ⟨i,I,rfl⟩ := mem_image.mp Y
      exact (mem_filter.mp I).2
    intro y Y z Z
    obtain ⟨i,I,rfl⟩ := mem_image.mp Y
    obtain ⟨k,K,rfl⟩ := mem_image.mp Z
    unfold F state len
    rw [←shifted,←shifted,Nat.add_sub_of_le (by unfold start;omega : start n≤height n)]
    exact (e i (sub I) k (sub K)).1
  let G := fun z => S.filter fun i => F i=z
  have b (z : ℕ) : (G z).card≤2^(201490*height n/1000000) := by
    have w : G z⊆V := (filter_subset ..).trans sub
    apply ForestSharpFiber.cap a p r (t:=start n) (by unfold start;omega) (w.trans s) j.1 j.2
    · exact fun i I k K => (mem_filter.mp I).2.trans (mem_filter.mp K).2.symm
    exact fun i I k K => (e i (w I) k (w K)).2
  have l : S⊆W.biUnion G := fun i I => mem_biUnion.mpr ⟨F i,mem_image_of_mem _ I,mem_filter.mpr ⟨I,rfl⟩⟩
  exact (card_le_card l).trans (card_biUnion_le.trans ((sum_le_card_nsmul _ _ _ (fun z _ => b z)).trans
    (Nat.mul_le_mul_right _ h)))

abbrev Pos (n : ℕ) := (Fin (n+1) × Bool) × Fin (start n+1)
theorem price (a : 2^128≤n) :
    Fintype.card (Pos n × Pos n)*(4*cost n)*2^(8*height n/1000000) ≤2^(2015*height n/10000) := by
  have size : 1000000000*(n+2000)≤height n := by
    rw [height,Nat.le_div_iff_mul_le (by decide : 0<10)]
    have r : 10000≤n := by omega
    clear a
    obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le r
    ring_nf;omega
  have l : Fintype.card (Fin (n+1) × Bool) ≤ 2^(n+2) := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,pow_succ]
    exact Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
  have t : Fintype.card (Fin (start n+1)) ≤ 2^((n+1)*6) := by
    rw [Fintype.card_fin,pow_mul]
    apply le_trans (show start n+1≤height n by unfold start;omega)
    exact (Nat.div_le_self _ _).trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le 6)
  have u : Fintype.card (Pos n)≤2^(n+2+(n+1)*6) := by
    rw [Fintype.card_prod,pow_add];exact Nat.mul_le_mul l t
  rw [Fintype.card_prod]
  apply le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul u u)))
  unfold cost
  rw [show (4:ℕ)=2^2 by decide]
  simp only [←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)
#print axioms mass
#print axioms price
end
end GuardLinkSharpMass
