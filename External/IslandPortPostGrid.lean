-- Lean 4.30.0-rc2. No safety hypothesis on the observed path.
import IslandPortPostFork
namespace IslandPortPostGrid
open ForestFork GuardPeelSpread GuardMissEnergy ForestMenuResidual IslandPortPostFork Finset Filter Classical
noncomputable section
theorem margin (m : ℕ) : ∃ W>0, ∀ g≥W, let n:=g/69
    n*(m*m*n*fee n)<2^(g/96) := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt 2 (by norm_num : (1:ℝ)<2)
  let C := (m+1)^2*384^2
  have c : 0<C := by unfold C;positivity
  obtain ⟨N,v⟩ := eventually_atTop.mp (h.eventually (gt_mem_nhds
    (by positivity : (0:ℝ)<1/C)))
  refine ⟨69*192*(N+10),by omega,fun g hg => ?_⟩
  let n := g/69
  let k := n/192
  have e := v k (by unfold k n;omega)
  rw [div_lt_div_iff₀ (by positivity) (by positivity),one_mul] at e
  have a : k^2*C<2^k := by exact_mod_cast e
  have b : n≤k*384 := by unfold k n;omega
  have r : n*(m*m*n)≤k^2*C := by
    calc
      _ ≤ k*384*((m+1)*(m+1)*(k*384)) := by gcongr <;> omega
      _ = _ := by unfold C;ring
  dsimp only
  rw [← mul_assoc]
  apply lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (r.trans_lt a)
    (show 0<fee n by unfold fee;positivity))
  unfold fee
  rw [show 8=2^3 by decide,← pow_add,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by unfold k n;omega)

def Grid (P : Family) (H : ℕ) (V : Selection) (m W i x : ℕ) :=
  ∃ T ⊆ levels P V i x H, T.card=m ∧ (∀ j∈T, i+W≤j) ∧
    (∀ j∈T, ∀ k∈T, j<k → j+W≤k) ∧
    ∃ f : ℕ × ℕ → ℕ, (∀ z∈T ×ˢ range m, f z∈states P V i x z.1) ∧
      ∀ z∈T ×ˢ range m, ∀ w∈T ×ˢ range m, z≠w →
        Disjoint (trace ((z.1-i)/69) (f z)) (trace ((w.1-i)/69) (f w))
theorem grid {P : Family} {H m W i x : ℕ} {V : Selection}
    (a : ∀ g≥W, let n:=g/69
      n*(m*m*n*fee n)<2^(g/96))
    (p : Fork P H V m W i x) : Grid P H V m W i x := by
  obtain ⟨_,T,s,h,v,e,g⟩ := p
  obtain ⟨U,l,k⟩ := le_card_iff_exists_subset_card.mp h
  refine ⟨U,l.trans s,k,fun j t => v j (l t),fun j t r u => e j (l t) r (l u),?_⟩
  apply pack (F:=fun z => states P V i x z.1) (N:=fun z => (z.1-i)/69)
  intro z hz
  have r := l (mem_product.mp hz).1
  have c := v _ r
  rw [card_product,k,card_range]
  exact lt_of_lt_of_le (a _ (by omega)) (g _ r)
variable (K : ℕ → ℕ → ℕ → ℕ) (A : ℕ → ℕ)
variable (C : ℕ → ℕ → ℕ → Finset ℕ) (Z : ℕ → ℕ → ℕ → ℕ → StripAnchor.Table)
local notation "Q" => ForestCombined.P K A C Z
theorem forced (bad : ∃ x, 0<x ∧ ¬GateTest.Converges x) (a : IslandPortIterLog.Valid A)
    (p : IslandPortMenuFee.FitsBook C Z) (m j0 R : ℕ) :
    ∃ W≥R, ∀ᶠ H in atTop, ∀ V : Selection, valid K A C Z H V →
      ∃ i≥j0, i<H ∧ ∃ x∈Q i, Fork Q H V m W i x ∧ Grid Q H V m W i x := by
  obtain ⟨L,h,u⟩ := margin m
  refine ⟨max L R,le_max_right ..,?_⟩
  filter_upwards [ForestFork.forced K A C Z bad a p m (max L R) j0 (by omega)] with H t
  intro V v
  obtain ⟨i,j,l,x,e,g⟩ := t V v
  exact ⟨i,j,l,x,e,g,grid (fun r b => u r (by omega)) g⟩
#print axioms margin
#print axioms forced
end
end IslandPortPostGrid
