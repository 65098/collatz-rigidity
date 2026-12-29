-- Lean 4.30.0-rc2. Preassigned targets may depend on the lower word and both lengths.
import StripProportion
import StripReturnLane
namespace StripAnchor
open GuardSourceTower StripTarget Classical Real CrossScale
noncomputable section
abbrev Table := ℕ → ℕ → ℕ → Finset ℕ
def Fits (Y : Table) := ∀ B W r, (Y B W r).card≤2^(W/48)
def row (Y : Table) (B W : ℕ) :=
  (Finset.range (2^B)).biUnion fun r =>
    (hits r B W W (Y B W r)).image (fun t => r+2^B*t)
def relevant (j : ℕ) := (Finset.range (j+1)).filter (fun W => 96≤W ∧ j≤W^8)
def loss (Y : Table) (j : ℕ) :=
  (relevant j).biUnion (fun W => row Y (j+1-W) W)
def bill (W : ℕ) := 136*((W:ℝ)^2*exp (-(W:ℝ)*(1/32768)))

theorem one {Y : Table} (p : Fits Y) (B : ℕ) {W : ℕ} (l : 96≤W) :
    ((row Y B W).card:ℝ) ≤ bill W * 2^(B+W) := by
  have z (r) : ((hits r B W W (Y B W r)).card:ℝ) ≤ bill W*2^W := by
    have a := StripProportion.uniform (B:=B) (r:=r) l (p B W r)
    have e : (W:ℝ)+1≤2*W := by
      have f : (96:ℝ)≤W := by exact_mod_cast l
      linarith
    unfold bill
    rw [show -(W:ℝ)*(1/32768)= -(W/32768:ℝ) by ring,exp_neg,
      ← div_eq_mul_inv,← mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀ (exp_pos _)]
    have t := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) e 2) (show (0:ℝ)≤2^W by positivity)
    linarith only [a,t]
  unfold row
  apply (Nat.cast_le.mpr Finset.card_biUnion_le).trans
  rw [Nat.cast_sum]
  apply (Finset.sum_le_card_nsmul _ _ (bill W*2^W)
    (fun r _ => (Nat.cast_le.mpr Finset.card_image_le).trans (z r))).trans
  rw [Finset.card_range,nsmul_eq_mul,pow_add]
  push_cast
  exact le_of_eq (by ring)

theorem reserve : Summable (fun W : ℕ => ((W:ℝ)^8+1)*bill W) := by
  have t (n : ℕ) : Summable (fun i : ℕ => (i:ℝ)^n*exp (-(i:ℝ)*(1/32768))) := by
    simpa only [neg_mul,mul_neg,mul_comm] using
      (Real.summable_pow_mul_exp_neg_nat_mul n (by norm_num : (0:ℝ)<1/32768))
  apply ((t 10).add (t 2) |>.mul_left 136).congr
  intro i;unfold bill;ring

theorem paid {Y : Table} (p : Fits Y) : Summable (mass (loss Y)) := by
  let f := fun W : ℕ => ((W:ℝ)^8+1)*bill W
  apply summable_of_sum_range_le (c:=∑' W, f W) (fun j => by unfold mass;positivity)
  intro N
  have v (j) (a : j∈Finset.range N) :
      mass (loss Y) j ≤ ∑ W∈Finset.range N, if W∈relevant j then bill W else 0 := by
    have t : relevant j ⊆ Finset.range N :=
      (Finset.filter_subset _ _).trans (Finset.range_mono (Finset.mem_range.mp a))
    rw [← Finset.sum_filter,show (Finset.range N).filter (fun W => W∈relevant j)=relevant j by
      ext W;exact ⟨fun r => (Finset.mem_filter.mp r).2, fun r => Finset.mem_filter.mpr ⟨t r,r⟩⟩]
    unfold mass loss
    rw [div_le_iff₀ (by positivity),Finset.sum_mul]
    apply (Nat.cast_le.mpr Finset.card_biUnion_le).trans
    rw [Nat.cast_sum]
    apply Finset.sum_le_sum
    intro W w
    obtain ⟨l,b,_⟩ := Finset.mem_filter.mp w
    have z := one p (j+1-W) b
    rwa [Nat.sub_add_cancel (Finset.mem_range.mp l).le] at z
  apply (Finset.sum_le_sum v).trans
  rw [Finset.sum_comm]
  apply le_trans _ (reserve.sum_le_tsum (Finset.range N)
    (fun i _ => by unfold bill;positivity))
  apply Finset.sum_le_sum
  intro W _
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  have t : (Finset.range N).filter (fun j => W∈relevant j) ⊆ Finset.range (W^8+1) :=
    fun _ e => Finset.mem_range.mpr (Nat.lt_succ_of_le
      (Finset.mem_filter.mp (Finset.mem_filter.mp e).2).2.2)
  apply mul_le_mul_of_nonneg_right _ (by unfold bill;positivity)
  simpa using (Nat.cast_le (α:=ℝ)).mpr (Finset.card_le_card t)

theorem avoids {Y : Table} {j k y : ℕ} (u : y<2^(j+1)) (a : k≤j)
    (l : 96≤j-k) (b : j≤(j-k)^8) (v : y∉loss Y j) :
    run y (j+1+(j-k))∉Y (k+1) (j-k) (y%2^(k+1)) := by
  intro e
  apply v
  have m : j-k∈relevant j :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),l,b⟩
  apply Finset.mem_biUnion.mpr
  refine ⟨_,m,?_⟩
  rw [show j+1-(j-k)=k+1 by omega]
  apply Finset.mem_biUnion.mpr
  refine ⟨_,Finset.mem_range.mpr (Nat.mod_lt y (Nat.two_pow_pos (k+1))),?_⟩
  apply Finset.mem_image.mpr
  refine ⟨y/2^(k+1),Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_,?_⟩,Nat.mod_add_div y _⟩
  · rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _),← pow_add,show j-k+(k+1)=j+1 by omega];exact u
  rw [Nat.mod_add_div,show k+1+(j-k)=j+1 by omega];exact e

def orbit : Table := fun _ W r => (Finset.range (2^(W/48))).image (run r)
theorem orbitFits : Fits orbit := fun _ _ _ => Finset.card_image_le.trans (Finset.card_range _).le

theorem delay {j k y m t : ℕ} (u : y<2^(j+1)) (a : k≤j)
    (l : 96≤j-k) (b : j≤(j-k)^8) (v : y∉loss orbit j)
    (g : m≤j+1+(j-k)) (d : t+(j+1+(j-k)-m)<2^((j-k)/48)) :
    run y m≠run (y%2^(k+1)) t := by
  intro e
  apply avoids u a l b v
  apply Finset.mem_image.mpr
  refine ⟨_,Finset.mem_range.mpr d,?_⟩
  rw [Clock24.shifted,← e,← Clock24.shifted,Nat.add_sub_of_le g]

#print axioms paid
#print axioms avoids
#print axioms delay
end
end StripAnchor
