-- Lean 4.30.0-rc2. Alternating matching cycles across shells of the same band.
import IslandPortRank
namespace IslandPortCycle
open IslandPortStamp Real
noncomputable section

def Delta (k N : ℕ) (a b : ℤ) :=
  |(b:ℝ)|≤2*N*2^k ∧ |(a:ℝ)*log 2+b*log 3|≤2*N/2^(3*k)

theorem matching {ι : Type} [Fintype ι] (k : ℕ) (y z : ι → ℕ)
    (perm : Equiv.Perm ι) (u v U V : ι → ℤ)
    (f : ∀ i, Stamp k (y i) (z i) (u i) (v i))
    (g : ∀ i, Stamp k (y i) (z (perm i)) (U i) (V i)) :
    Delta k (Fintype.card ι) (∑ i, (U i-u i)) (∑ i, (V i-v i)) := by
  constructor
  · push_cast
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply le_trans (b:=∑ _i : ι, (2:ℝ)*2^k)
    · apply Finset.sum_le_sum
      intro i _
      have a := (f i).1
      have b := (g i).1
      have : |V i-v i|≤2*(2:ℤ)^k := (abs_sub _ _).trans (by omega)
      exact_mod_cast this
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul];exact le_of_eq (by ring)
  let A := fun i => (U i:ℝ)*log 2+V i*log 3
  let B := fun i => (u i:ℝ)*log 2+v i*log 3
  let c := fun i => log (z (perm i))-log (z i)
  have zc : ∑ i, c i=0 := by
    unfold c
    rw [Finset.sum_sub_distrib,Equiv.sum_comp perm (fun i => log (z i)),sub_self]
  have r (i : ι) : |A i-B i-c i|≤2*(1/2^(3*k)) := by
    have a := abs_le.mp (f i).2
    have b := abs_le.mp (g i).2
    unfold A B c
    rw [abs_le];constructor <;> linarith
  have m := (Finset.abs_sum_le_sum_abs (fun i => A i-B i-c i) Finset.univ).trans
    (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => r i))
  rw [Finset.sum_sub_distrib,zc,sub_zero,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at m
  push_cast
  have e : (∑ i, ((U i:ℝ)-u i))*log 2+(∑ i, ((V i:ℝ)-v i))*log 3=∑ i, (A i-B i) := by
    rw [Finset.sum_mul,Finset.sum_mul,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    unfold A B;ring
  rw [e]
  exact m.trans (le_of_eq (by ring))

theorem rank {k N M : ℕ} {a b c d : ℤ} (w : 32*N*M≤2^k)
    (p : Delta k N a b) (q : Delta k M c d) : a*d=c*b := by
  obtain ⟨u,l⟩ := p
  obtain ⟨v,m⟩ := q
  have t := mul_le_mul l v (abs_nonneg _) (by positivity)
  have r := mul_le_mul m u (abs_nonneg _) (by positivity)
  rw [← abs_mul] at t r
  have e := (abs_sub _ _).trans (add_le_add t r)
  rw [show ((a:ℝ)*log 2+b*log 3)*d-(c*log 2+d*log 3)*b =
      (a*d-c*b:ℝ)*log 2 by ring,abs_mul,abs_of_pos (by linarith [Real.log_two_gt_d9] : 0<log 2)] at e
  have s : 2*(N:ℝ)/2^(3*k)*(2*M*2^k)+2*(M:ℝ)/2^(3*k)*(2*N*2^k)≤1/4 := by
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    have j : 32*(N:ℝ)*M≤2^(2*k) := by
      exact_mod_cast (w.trans (Nat.pow_le_pow_right (by decide) (by omega : k≤2*k)))
    rw [show 3*k=2*k+k by omega,pow_add]
    linarith only [mul_le_mul_of_nonneg_right j (by positivity : (0:ℝ)≤2^k)]
  by_contra! n
  have z : 1≤|(a:ℝ)*d-c*b| := by exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr n)
  have g := mul_le_mul_of_nonneg_right z (show 0≤log 2 by linarith [Real.log_two_gt_d9])
  linarith [Real.log_two_gt_d9]
#print axioms matching
#print axioms rank
end
end IslandPortCycle
