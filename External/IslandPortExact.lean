-- Lean 4.30.0-rc2. Exact conservation on short alternating cycles.
import IslandPortUnique
namespace IslandPortExact
open IslandPortCycle IslandPortStamp IslandPortGap IslandPortUnique StripClock
open Filter

theorem cycle {ι : Type} [Fintype ι] {n W : ℕ} (y z : ι → ℕ)
    (perm : Equiv.Perm ι) (u v U V : ι → ℤ)
    (f : ∀ i, Label n (y i) (z i) (u i) (v i))
    (g : ∀ i, Label n (y i) (z (perm i)) (U i) (V i))
    (l : ∀ i, (u i).natAbs≤W) (r : ∀ i, (U i).natAbs≤W)
    (p : Fintype.card ι*W≤n/7) (q : 4*Fintype.card ι<2^(n/7)) :
    (∑ i, U i)=(∑ i, u i) ∧ (∑ i, V i)=(∑ i, v i) := by
  have d := matching (n/7) y z perm u v U V (fun i => (info (f i)).1) (fun i => (info (g i)).1)
  have a : (∑ i, (U i-u i)).natAbs≤2*(n/7) := by
    have b : |∑ i, (U i-u i)|≤∑ _i : ι, (2*(W:ℤ)) := by
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum
      intro i _
      have := l i
      have := r i
      rw [abs_le];omega
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
      show (Fintype.card ι:ℤ)*(2*W)=2*((Fintype.card ι*W:ℕ):ℤ) by push_cast;ring] at b
    rw [abs_le] at b
    omega
  have w := IslandPortGap.gap d q a
  simpa only [Finset.sum_sub_distrib,sub_eq_zero] using w

theorem room (N : ℕ) : ∀ᶠ h : ℕ in atTop,
    N*span h≤(h/2)/7 ∧ 4*N<2^((h/2)/7) := by
  filter_upwards [short (14*N),eventually_ge_atTop (56*N)] with h g l
  rw [mul_assoc] at g
  have := Nat.lt_two_pow_self (n:=(h/2)/7)
  omega
#print axioms cycle
#print axioms room
end IslandPortExact
