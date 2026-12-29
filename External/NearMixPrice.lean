import NearMix

/-! Group the error sum by quotient. A quotient has at most 16L
preimages, and the number of shortcut clocks costs another factor 16L. -/
namespace NearMix
open Finset
noncomputable section

def row (j : ℕ) := ((j:ℝ)+1)*err j
def charge (L i : ℕ) := 20*(16*(L:ℝ))*row (k L i)
def loss (L i : ℕ) := charge L i + (1/2:ℝ)^i
def base : ℝ := 4 + 20*16^2*(∑' j, row j)
def C := base / UnitUniform.delta

theorem err_nonneg (j : ℕ) : 0 ≤ err j := by
  unfold err SyracuseSmooth.err SyracuseSmooth.C
  split <;> positivity

theorem row_nonneg (j : ℕ) : 0 ≤ row j := mul_nonneg (by positivity) (err_nonneg _)

theorem paid : Summable row := by
  apply (summable_nat_add_iff 1).mp
  have a := Real.summable_one_div_nat_pow.mpr (by decide : 1 < 5)
  have b := Real.summable_one_div_nat_pow.mpr (by decide : 1 < 6)
  apply ((summable_nat_add_iff 1).mpr ((a.add b).mul_left SyracuseSmooth.C)).congr
  intro j
  simp only [row,err,if_neg (Nat.succ_ne_zero _),SyracuseSmooth.err]
  have p : (0:ℝ) < ↑(j+1 : ℕ) := by positivity
  field_simp

theorem price {L : ℕ} (l : 0<L) (i : ℕ) :
    (10*(i:ℝ)+1) * (2*err (k L i)) ≤ charge L i := by
  have b : i+1 ≤ (16*L)*(k L i +1) := by
    rw [Nat.mul_add,Nat.mul_one]
    have p := Nat.mod_lt i (by omega : 0<16*L)
    have t := Nat.mod_add_div i (16*L)
    unfold k
    omega
  have u : (i:ℝ)+1 ≤ (16*L)*((k L i:ℝ)+1) := by exact_mod_cast b
  unfold charge row
  rw [←mul_assoc,←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (err_nonneg _)
  linarith only [u]

theorem repeat_bound {L : ℕ} (l : 0<L) (n : ℕ) :
    (∑ j ∈ range n, row (k L j)) ≤ 16*(L:ℝ)*(∑' t, row t) := by
  have a (i : ℕ) (hi : i ∈ range n) : k L i ∈ range n :=
    mem_range.mpr ((Nat.div_le_self i _).trans_lt (mem_range.mp hi))
  rw [←sum_fiberwise_of_maps_to (g:=k L) a]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (paid.sum_le_tsum (range n) (fun j _ => row_nonneg j)) (by positivity : (0:ℝ) ≤ 16*L))
  rw [mul_sum]
  apply sum_le_sum
  intro j _
  let E := (range n).filter (fun i => k L i = j)
  have sub : E ⊆ Ico (16*L*j) (16*L*j + 16*L) := by
    intro i hi
    have v : i/(16*L) = j := (mem_filter.mp hi).2
    have p := Nat.mod_lt i (by omega : 0<16*L)
    have t := Nat.mod_add_div i (16*L)
    rw [v] at t
    exact mem_Ico.mpr ⟨by omega,by omega⟩
  have u := card_le_card sub
  rw [Nat.card_Ico,Nat.add_sub_cancel_left] at u
  apply le_trans (b:=∑ _i ∈ E, row j) (le_of_eq (sum_congr rfl
    (fun i hi => congrArg row (mem_filter.mp hi).2)))
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast u) (row_nonneg _)

theorem nonneg (L j : ℕ) : 0 ≤ loss L j :=
  add_nonneg (mul_nonneg (by positivity) (row_nonneg _)) (by positivity)

theorem total {L : ℕ} (l : 0<L) (n : ℕ) :
    2 + (∑ j ∈ range n, loss L j) ≤ base * (L:ℝ)^2 := by
  have g : (∑ j ∈ range n, (1/2:ℝ)^j) ≤ 2 := by
    have s := hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (1/2:ℝ)<1)
    apply le_trans (s.summable.sum_le_tsum _ (fun j _ => by positivity))
    rw [s.tsum_eq]
    norm_num
  have u := mul_le_mul_of_nonneg_left (repeat_bound l n)
    (by positivity : (0:ℝ) ≤ 20*(16*L))
  have v : (1:ℝ) ≤ L := by exact_mod_cast l
  unfold base loss charge
  rw [sum_add_distrib,←mul_sum]
  nlinarith only [u,g,v]

theorem base_pos : 0 < base := by
  have p : 0 ≤ ∑' j, row j := tsum_nonneg row_nonneg
  unfold base
  positivity

theorem le_C : base ≤ C := (le_div_iff₀ UnitUniform.delta_pos).mpr
  (mul_le_of_le_one_right base_pos.le UnitUniform.delta_le_one)

#print axioms price
#print axioms repeat_bound
#print axioms total
end
end NearMix
