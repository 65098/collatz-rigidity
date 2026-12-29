-- Lean 4.30.0-rc2. Unconditional, uncoloured comparison on actual Collatz inputs.
import StripNearTest
namespace StripNearControl
open ForestGateFamily ForestLateScale StripNearTest StripFuzzyExtra StripFuzzySpan
open GuardDualFuture Finset Classical
noncomputable section
theorem rectangle {n : ℕ} (a : 2^128≤n) :
    ∃ L R : Finset ℕ, L⊆shell n ∧ R⊆shell n ∧
      2^(49*height n/100)≤L.card ∧ 2^(height n-2)≤R.card ∧
      ∀ x∈L,∀ y∈R,∀ t≤last n, ¬Near (2^cut n t) (2^t) x y := by
  have l : 6*(n+1)+20≤height n/100 := by
    rw [Nat.le_div_iff_mul_le (by decide : 0<100),height,Nat.le_div_iff_mul_le (by decide : 0<10)]
    have k : 1000≤n := by omega
    clear a
    obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le k;ring_nf;omega
  let B := height n
  let z := 2^(B-1)
  let M := 2^(49*B/100)
  have hz : z*2=2^B := by rw [show z=2^(B-1) by rfl,← pow_succ,Nat.sub_add_cancel (by unfold B;omega : 1≤B)]
  have hM : M≤z := Nat.pow_le_pow_right (by decide) (by unfold B;omega)
  let L := Ioc z (z+M)
  have s : L⊆shell n := by
    intro x p
    obtain ⟨u,v⟩ := mem_Ioc.mp p
    exact mem_Ioc.mpr ⟨u,v.trans (show z+M≤2^B by omega)⟩
  refine ⟨L,good n z,s,sdiff_subset,?_,?_,?_⟩
  · unfold L;rw [Nat.card_Ioc];change M≤z+M-z;omega
  · have k := many n z
    have b : (last n+1)*2^(height n-cut n 0+12)≤2^(height n-2) := by
      apply (Nat.mul_le_mul_right _ (ForestLateScale.length n)).trans
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by unfold cut last;omega)
    have v : 2^(height n-2)*2=z := by
      rw [← pow_succ,show height n-2+1=height n-1 by omega]
    have q : (shell n).card=z := by
      unfold shell;rw [Nat.card_Ioc];change 2^B-z=z;omega
    omega
  intro x p y w t q
  have v : M≤reach n := large n
  obtain ⟨u,b⟩ := mem_Ioc.mp p
  exact avoid w (s p) (by unfold Around;omega) q
#print axioms rectangle
end
end StripNearControl
