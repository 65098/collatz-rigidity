import DensityRange

namespace DensityFloor
open Finset PortResidualBand PortResidualSpan PortResidualSum PortResidualRim
open PortResidualCriterion CentralSupport FoldShell HeightGain TernaryBand
open WordClasses Clock24 CrossScale OddCharge DensityRange

/-- At late depths the old shared ceiling is already below every central endpoint. -/
theorem above {d n s : ℕ} (hn : 16 ≤ n) (lo : 7*(n*n)/4 ≤ d) (hi : d ≤ 2*(n*n))
    (hs : cost d s ≤ 2*1*d) : 2*2^(n*n) < 3^s := by
  have e := (mem_Icc.mp (centerRange hs hi (m:=2*n) (by nlinarith))).2
  have t : 16*n ≤ n*n := by nlinarith
  let k := n*n/3+2
  have a : n*n+1 < 3*k := by
    unfold k
    omega
  have b : 2*k ≤ s := by unfold k; omega
  rw [mul_comm,←pow_succ]
  apply lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide : 1 < 2) a)
  rw [pow_mul]
  apply le_trans (Nat.pow_le_pow_left (by decide : 2^3 ≤ 3^2) k)
  rw [←pow_mul]
  exact Nat.pow_le_pow_right (by decide) b

theorem lower {d n : ℕ} (hn : 16 ≤ n) (lo : 7*(n*n)/4 ≤ d) (hi : d ≤ 2*(n*n)) :
    3^d ≤ K 1 * CentralSupport.window 1 d (2*2^(n*n)) := by
  let H := 2*2^(n*n)
  let paid := fun k : Key => if cost d k.2 ≤ 2*1*d then miss H k.1 else 0
  have q (m : ℕ) (a : m ≤ 2^d) :
      2*d*m ≤ 2*d * bill (fun i => paid (key d (2^d+i))) m +
      bill (fun i => cost d (odds (2^d+i) d)) m := by
    induction m with
    | zero => simp [bill]
    | succ m ih =>
      have h := ih (by omega)
      rw [bill,bill,mul_add,mul_add]
      have t : 2*d ≤ 2*d * paid (key d (2^d+m)) + cost d (odds (2^d+m) d) := by
        simp only [paid,key]
        split
        · rename_i hs
          have u := above hn lo hi hs
          have v := (band (show Shell d (2^d+m) from ⟨by omega,by omega⟩)).1
          have z : ¬ Safe H (run (2^d+m) d) := by
            rintro ⟨j,_,g⟩
            exact (u.trans_le v).not_ge (g 0 (Nat.zero_le _))
          simp [miss,z]
        · omega
      omega
  have b := q (2^d) le_rfl
  rw [variance] at b
  have dp : 0 < d := by have : 256 ≤ n*n := by nlinarith
                        omega
  have cnt : 2^d ≤ 2 * count d (2^d) paid := by
    unfold CentralSupport.count
    apply Nat.le_of_mul_le_mul_left _ dp
    rw [←mul_assoc,mul_comm d 2]
    rw [mul_assoc 2 d] at b
    omega
  have u := CentralSupport.uniform d (2^d) 102 paid (by
    intro k
    unfold paid miss
    split_ifs <;> omega)
  have v := Nat.mul_le_mul_left (51*3^d) cnt
  rw [← mul_assoc,mul_right_comm 51 (3^d) 2] at v
  have t := Nat.le_of_mul_le_mul_right (v.trans u) (by positivity : 0 < 2^d)
  change 3^d ≤ 102^3 * weight d (2^d) paid
  omega

theorem floor {n : ℕ} (hn : 16 ≤ n) :
    (2*(n*n)+1-7*(n*n)/4)*3^(2*(n*n)) ≤
    K 1*((2*(2*n)+1)*billAt 4 (n*n) (2*(n*n))) := by
  let l := 7*(n*n)/4
  let r := 2*(n*n)
  let H := 2*2^(n*n)
  have sub : keep 1 l r ⊆ keep 4 (n*n) r := by
    intro s S
    obtain ⟨a,d,D,h⟩ := mem_filter.mp S
    obtain ⟨p,q⟩ := mem_Icc.mp D
    exact mem_filter.mpr ⟨a,d,mem_Icc.mpr ⟨by unfold l at p; omega,q⟩,by omega⟩
  have ub : amount 1 l r (2*n) H ≤ billAt 4 (n*n) r := by
    unfold amount billAt
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _))
    apply sum_le_sum
    intro s _
    apply Nat.mul_le_mul_right
    apply card_le_card
    intro y Y
    obtain ⟨a,b⟩ := atLayer.mp Y
    exact atLayer.mpr ⟨lift a (min_le_left ..),b⟩
  have av := avg (c:=1) (r:=r) (m:=2*n) (by unfold r; nlinarith) l H
  apply le_trans _ (Nat.mul_le_mul_left (K 1) (av.trans (Nat.mul_le_mul_left _ ub)))
  change (r+1-l)*3^r ≤ _
  rw [mul_sum,←Nat.card_Icc,←smul_eq_mul (Icc l r).card,←sum_const]
  apply sum_le_sum
  intro d D
  obtain ⟨a,b⟩ := mem_Icc.mp D
  rw [←mul_assoc]
  apply le_trans _ (Nat.mul_le_mul_right _ (lower hn a b))
  rw [←pow_add,Nat.add_sub_of_le b]

theorem impossible {n : ℕ} (hn : 16 ≤ n) :
    ¬ target 4 (n*n) (2*(n*n)) (2*(4+1)*n) := by
  intro b
  have a := floor hn
  have e : 2*(n*n)+1-n*n ≤ 4*(2*(n*n)+1-7*(n*n)/4) := by omega
  apply b.not_ge
  apply le_trans (Nat.mul_le_mul_right _ e)
  rw [mul_assoc]
  apply le_trans (Nat.mul_le_mul_left 4 a)
  rw [←mul_assoc 4,←mul_assoc,←mul_assoc (K 4)]
  apply Nat.mul_le_mul_right
  unfold K
  omega

theorem square_obstruction :
    ¬ (∀ c L : ℕ, ∃ n > L, 2*DensitySquare.D c * baseBill c (n*n) (2*(n*n))
      ≤ n*3^(2*(n*n))) := by
  intro p
  obtain ⟨n,g,b⟩ := p 4 (16+4+2*4+8*DensitySquare.D 4)
  exact impossible (by omega : 16 ≤ n) (DensitySquare.absorb (by omega) b)

#print axioms square_obstruction
end DensityFloor
