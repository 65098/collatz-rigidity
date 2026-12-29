-- Lean 4.30.0-rc2. Condition on EVERY lower word, even exceptional ones.
-- The chosen target list may depend on the word and both lengths.
import StripLowOdd
import IslandPortReturn
namespace StripLowFiber
open StripLowOdd CrossScale Clock24 GuardSourceTower Classical
noncomputable section

def row (j n k x m v : ℕ) := (Finset.range (2^(j+1))).filter fun y =>
    y%2^(k+1)=x ∧ run y m=v ∧ high (2^(8*n)) m y

theorem one {j n k m : ℕ} (x v : ℕ) (e : k+7*n≤j) (a : m<2^n) :
    (row j n k x m v).card ≤ 2^n * 2^(j-k-7*n) := by
  let D := j-k-7*n
  have sep {y z} (u : y∈row j n k x m v) (b : z∈row j n k x m v)
      (l : y<z) (o : odds y m=odds z m) (r : y/2^(k+1)%2^D=z/2^(k+1)%2^D) : False := by
    obtain ⟨_,p,h,g⟩ := Finset.mem_filter.mp u
    obtain ⟨c,q,f,_⟩ := Finset.mem_filter.mp b
    have u0 := spread g (h.trans f.symm) o
    have s := Nat.mod_add_div y (2^(k+1))
    have t := Nat.mod_add_div z (2^(k+1))
    rw [p] at s;rw [q] at t
    have w : y/2^(k+1)<z/2^(k+1) := by
      by_contra! no
      have := Nat.mul_le_mul_left (2^(k+1)) no
      omega
    have b0 : 2^D≤z/2^(k+1)-y/2^(k+1) :=
      Nat.le_of_dvd (by omega) ((Nat.modEq_iff_dvd' w.le).mp r)
    have h0 := Nat.mul_le_mul_left (2^(k+1)) b0
    rw [Nat.mul_sub] at h0
    have g0 : 2^(k+1)*2^D ≤ z-y := by omega
    have q0 := (Nat.mul_le_mul_left (2^(8*n)) g0).trans u0
    rw [← pow_add,← pow_add,show 8*n+(k+1+D)=n+(j+1) by unfold D;omega,pow_add] at q0
    exact (Nat.mul_lt_mul_of_le_of_lt a.le (Finset.mem_range.mp c) (Nat.two_pow_pos n)).not_ge q0
  change _ ≤ 2^n*2^D
  rw [← Finset.card_range (2^n),← Finset.card_range (2^D),← Finset.card_product]
  apply Finset.card_le_card_of_injOn (fun y => (odds y m,y/2^(k+1)%2^D))
  · intro y _
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr ((StripLiftRisk.oddLe _ _).trans_lt a),
      Finset.mem_range.mpr (Nat.mod_lt _ (Nat.two_pow_pos _))⟩
  intro y h z g u
  have o : odds y m=odds z m := congrArg Prod.fst u
  have r : y/2^(k+1)%2^D=z/2^(k+1)%2^D := congrArg Prod.snd u
  rcases lt_trichotomy y z with l|l|l
  · exact (sep h g l o r).elim
  · exact l
  exact (sep g h l o.symm r.symm).elim

def block (j n k x : ℕ) (Y : Finset ℕ) := (Finset.range (2^n)).biUnion fun m =>
  Y.biUnion fun v => row j n k x m v

theorem count {j n k : ℕ} (x : ℕ) {Y : Finset ℕ} (e : k+7*n≤j) (b : Y.card≤2^n) :
    (block j n k x Y).card * (2^n)^4 ≤ 2^(j-k) := by
  have l : (block j n k x Y).card≤2^n*(2^n*(2^n*2^(j-k-7*n))) := by
    apply Finset.card_biUnion_le.trans
    apply (Finset.sum_le_card_nsmul _ _ (2^n*(2^n*2^(j-k-7*n))) (fun m a => ?_)).trans
    · rw [Finset.card_range,smul_eq_mul]
    apply Finset.card_biUnion_le.trans
    apply (Finset.sum_le_card_nsmul _ _ _ (fun t _ => one x t e (Finset.mem_range.mp a))).trans
    rw [smul_eq_mul]
    exact Nat.mul_le_mul_right _ b
  apply (Nat.mul_le_mul_right _ l).trans
  rw [← pow_mul,← pow_add,← pow_add,← pow_add,← pow_add,show
    n+(n+(n+(j-k-7*n)))+n*4=j-k by omega]

def scales (j k : ℕ) := (Finset.range (j+1)).filter fun n => j+1≤2^n ∧ k+7*n≤j
def book (Z : ℕ → ℕ → Finset ℕ) (k x j : ℕ) :=
  (scales j k).biUnion fun n => block j n k x (Z j n)

variable (Z : ℕ → ℕ → Finset ℕ) (k x : ℕ)
theorem estimate (b : ∀ j n, (Z j n).card≤2^n) (j : ℕ) :
    ((book Z k x j).card:ℝ)/2^(j-k) ≤ 1/((j:ℝ)+1)^3 := by
  have h : (book Z k x j).card * (j+1)^4 ≤ (j+1)*2^(j-k) := by
    apply (Nat.mul_le_mul_right _ Finset.card_biUnion_le).trans
    rw [Finset.sum_mul]
    apply (Finset.sum_le_card_nsmul _ _ (2^(j-k)) (fun n t => ?_)).trans
    · rw [smul_eq_mul];exact Nat.mul_le_mul_right _
        ((Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (Finset.card_range _))
    obtain ⟨_,l,v⟩ := Finset.mem_filter.mp t
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left l 4)).trans (count x v (b _ _))
  rw [pow_succ,← mul_assoc,mul_comm (j+1) (2^(j-k))] at h
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast Nat.le_of_mul_le_mul_right h (by omega : 0<j+1)

theorem total (b : ∀ j n, (Z j n).card≤2^n) (H : ℕ) :
    (∑ j∈(Finset.range H).filter (k<·), ((book Z k x j).card:ℝ)/2^(j-k)) ≤
      1/((k:ℝ)+1)^2 := by
  let f := fun j : ℕ => 1/((j:ℝ)+1)^2
  have l (j : ℕ) (m : k<j) : ((book Z k x j).card:ℝ)/2^(j-k) ≤ f (j-1)-f j := by
    apply (estimate Z k x b j).trans
    unfold f
    rw [Nat.cast_sub (by omega : 1≤j),Nat.cast_one,sub_add_cancel]
    have p : 0<(j:ℝ) := by exact_mod_cast (show 0<j by omega)
    field_simp
    nlinarith [sq_nonneg (j:ℝ)]
  by_cases g : k<H
  · rw [show (Finset.range H).filter (k<·) = Finset.Ico (k+1) H by ext; simp; omega]
    apply (Finset.sum_le_sum (fun j p => l j (Finset.mem_Ico.mp p).1)).trans
    rw [show (∑ j∈Finset.Ico (k+1) H, (f (j-1)-f j)) =
      ∑ j∈Finset.Ico k (H-1), (f j-f (j+1)) by
        have t := Finset.sum_Ico_add' (fun j => f (j-1)-f j) k (H-1) 1
        rw [Nat.sub_add_cancel (by omega : 1≤H)] at t
        simpa using t.symm]
    have t := Finset.sum_Ico_sub f (by omega : k≤H-1)
    rw [Finset.sum_sub_distrib] at t ⊢
    have p : 0 ≤ f (H-1) := by unfold f;positivity
    change _ ≤ f k
    linarith
  rw [show (Finset.range H).filter (k<·) = ∅ by ext; simp;omega,Finset.sum_empty]
  positivity
#print axioms one
#print axioms count
#print axioms estimate
#print axioms total
end
end StripLowFiber
