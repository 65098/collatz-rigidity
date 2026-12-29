-- Lean 4.30.0-rc2. Reverse through a genuinely bounded excursion using OddCharge.upper.
import IslandPortMenuHits
namespace IslandPortRealMenu
open OddCharge CrossScale Clock24 Classical StripAnchor
noncomputable section

def Safe (L x n : ℕ) := ∀ i<n, run x i%2=1 → x≤L*(3*run x i+1)
theorem near {L x n : ℕ} (p : Safe L x n) :
    x≤2*(n*L) ∨ top x n ≤ 3^odds x n*(x+2*(n*L)) := by
  by_cases b : x≤2*(n*L)
  · exact .inl b
  right
  have v := OddCharge.upper x n x (fun _ => L) p
  have s (k) : OddCharge.bill (fun _ => L) k=k*L := by
    induction k with
    | zero => simp [OddCharge.bill]
    | succ k ih => rw [OddCharge.bill,ih,Nat.succ_mul]
  rw [s] at v
  have e : top x n = base x n+loss x n := (Nat.add_sub_of_le (ordered x n)).symm
  have a : n*L*loss x n ≤ x*loss x n - n*L*loss x n := by
    have := Nat.mul_le_mul_right (loss x n) (le_of_not_ge b)
    rw [mul_assoc] at this
    omega
  have g : loss x n ≤ 3^odds x n*(2*(n*L)) := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0<x)
    have h : n*L*top x n=n*L*base x n+n*L*loss x n := by rw [← mul_add,← e]
    rw [show x*(3^odds x n*(2*(n*L))) = 2*(n*L*base x n) by unfold base;ring]
    omega
  rw [mul_add]
  change top x n≤base x n+_
  omega

def M (W : ℕ) := 2^(W/384)
def q (W : ℕ) := 2*(M W*M W)+1
def menu (W : ℕ) (Z : Finset ℕ) :=
  Finset.range (q W) ∪
  (Z ×ˢ Finset.range (M W) ×ˢ Finset.range (M W) ×ˢ Finset.range (q W)).image
    (fun p => 2^p.2.1*p.1 / 3^p.2.2.1 - p.2.2.2)

theorem mem {W x n : ℕ} {Z : Finset ℕ} (t : n<M W) (p : Safe (M W) x n)
    (v : run x n ∈ Z) : x∈menu W Z := by
  have r := Nat.mul_le_mul_right (M W) t.le
  rcases near p with l|l
  · exact Finset.mem_union_left _ (Finset.mem_range.mpr (by unfold q;omega))
  let z := top x n / 3^odds x n
  have a : x≤z := (Nat.le_div_iff_mul_le (by positivity)).mpr
    (by rw [mul_comm];exact ordered x n)
  have b : z≤x+2*(n*M W) := Nat.le_of_mul_le_mul_left
    ((Nat.mul_div_le (top x n) (3^odds x n)).trans l) (by positivity)
  apply Finset.mem_union_right
  refine Finset.mem_image.mpr ⟨(run x n,n,odds x n,z-x),Finset.mem_product.mpr
    ⟨v,Finset.mem_product.mpr ⟨Finset.mem_range.mpr t,Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr ((Competition.oddsBound _ _).trans_lt t),Finset.mem_range.mpr ?_⟩⟩⟩,?_⟩
  · change z-x<q W
    unfold q;omega
  change z-(z-x)=x;omega

theorem card {W : ℕ} {Z : Finset ℕ} (b : 384≤W) (u : Z.card≤M W) :
    (menu W Z).card≤2^(W/48) := by
  have a : 2≤M W := by
    unfold M
    exact (show 2=2^1 by decide).le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have e : q W≤3*M W^2 := by
    unfold q;rw [pow_two];nlinarith
  apply (Finset.card_union_le _ _).trans
  apply (Nat.add_le_add_left Finset.card_image_le _).trans
  simp only [Finset.card_product,Finset.card_range]
  calc
    _ ≤ 3*M W^2+M W*(M W*(M W*(3*M W^2))) := by gcongr
    _ ≤ 6*M W^5 := by nlinarith only [Nat.pow_le_pow_right (by omega : 0<M W) (by decide : 2≤5)]
    _ ≤ M W^3*M W^5 := Nat.mul_le_mul_right _ ((by decide : 6≤2^3).trans (Nat.pow_le_pow_left a 3))
    _ ≤ _ := by rw [← pow_add,M,← pow_mul];exact Nat.pow_le_pow_right (by decide) (by omega)
#print axioms near
#print axioms mem
#print axioms card
end
end IslandPortRealMenu
