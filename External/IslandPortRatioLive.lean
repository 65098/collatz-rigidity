-- Lean 4.30.0-rc2. Charges on the genuine common low parameter.
import IslandPortRatioTree
import StripTriNetwork
namespace IslandPortRatioLive
open IslandPortRatioFork IslandPortRatioReduced IslandPortRatioTree
open GuardDualTable GuardDualStrip ForestGateFamily GuardPackShape StripTriNetwork Finset Classical
noncomputable section
variable {n : ℕ} {S : Finset ℕ} {D : ℕ → Data n}
theorem common {F : Data n} (d : Ok F) (j : Fin (n+1)) {t : ℕ} (p : t≤base n) :
    diff (X F j) t=diff (low F) t ∧ gap (X F j) t=gap (low F) t := by
  have l := (d.2 j).1.1
  have e : X F j%2^t=low F%2^t := by
    unfold X prefixAt low
    rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (show t≤F.h j+1 by unfold base at p;omega)),
        Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 p)]
  obtain ⟨_,a,b⟩ := inherit e
  exact ⟨exactDiff e,by unfold gap;rw [a,b]⟩
def shared (S : Finset ℕ) (D : ℕ → Data n) (x : ℕ) :=
  (range (base n)).filter fun t => ∃ k, 1≤k ∧ ¬2^k ∣ gap x t ∧
    ∀ i∈S, x%2^t=low (D i)%2^t → ∃ j, hit k (X (D i) j) t

theorem charge (g : live S D) :
    (∑ i∈S, 2^(shared S D (low (D i))).card) ≤ 2^base n := by
  have z : Grid S D := g.1.1.1.1.1
  let A := S.image (fun i => low (D i))
  have a : A ⊆ range (2^base n) := by
    intro x u
    obtain ⟨i,b,rfl⟩ := mem_image.mp u
    exact mem_range.mpr (Nat.mod_lt _ (Nat.two_pow_pos _))
  have q := budget a
  unfold A at q
  rw [sum_image (GuardDualOrder.distinct z)] at q
  apply le_trans _ q
  apply sum_le_sum
  intro i e
  apply Nat.pow_le_pow_right (by decide)
  apply card_le_card
  intro t u
  obtain ⟨b,k,l,v,h⟩ := mem_filter.mp u
  refine mem_filter.mpr ⟨b,k,l,v,?_⟩
  intro y d r
  obtain ⟨j,f,rfl⟩ := mem_image.mp d
  obtain ⟨m,w⟩ := h j f r
  unfold hit at w ⊢
  rwa [(common (z.1.1 j f) m (mem_range.mp b)).1] at w

theorem witness (g : live S D) :
    ∃ i∈S, (shared S D (low (D i))).card+97*height n/100 ≤ base n := by
  have c := g.1.2.2
  have pos := (Nat.two_pow_pos _).trans_le c
  by_contra! e
  let k := 97*height n/100
  have l : k≤base n := by unfold k height base;omega
  have h : 2^k*2^(base n-k+1)≤2^base n := by
    apply le_trans _ (charge g)
    apply (Nat.mul_le_mul_right _ c).trans
    rw [← smul_eq_mul,← sum_const]
    exact sum_le_sum (fun i u => Nat.pow_le_pow_right (by decide) (by have := e i u;unfold k;omega))
  rw [← pow_add,show k+(base n-k+1)=base n+1 by omega,pow_succ] at h
  have := Nat.two_pow_pos (base n);omega
#print axioms charge
#print axioms witness
end
end IslandPortRatioLive
