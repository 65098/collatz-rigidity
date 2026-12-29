import OddVisitLocal

namespace PooledSource
open Classical Finset Clock24 CrossScale CentralSupport WordClasses PortResidualBand
open DensityDescent PortResidualMask GateTest
noncomputable section
variable {c n : ℕ}

def bands (n : ℕ) := (Icc (49*n) (51*n)).filter fun s =>
  CentralSupport.cost (100*n) s ≤ 2*n.log2*(100*n)
def levels (n : ℕ) := Icc (26*n) (48*n)
def flag (n : ℕ) (k : Key) :=
  if k.2 ∈ bands n ∧ k.1 ∈ blocked (bits k.2) then 1 else 0

theorem bill (n : ℕ) :
    (n+1)^4 * weight (100*n) (2^(100*n)) (flag n) ≤ (2*n+1)*(6*3^(100*n)) := by
  let d := 100*n
  let P := fun s => (blocked (bits s)).image (fun y => (y,s))
  let f := fun k : Key => flag n k * 3^(d-k.2)
  have bound (s) (S : s ∈ bands n) : (n+1)^4 * ∑ k ∈ P s, f k ≤ 6*3^d := by
    obtain ⟨lo,hi⟩ := mem_Icc.mp (mem_filter.mp S).1
    have u := (Nat.mul_le_mul_left (blocked (bits s)).card
      (Nat.pow_le_pow_left (by omega : n+1 ≤ s+1) 4)).trans (LandingConcentration.tail s)
    have k : (P s).card * (n+1)^4 ≤ 6*3^s :=
      (Nat.mul_le_mul_right _ card_image_le).trans u
    have e : ∑ j ∈ P s, f j ≤ (P s).card * 3^(d-s) := by
      rw [←smul_eq_mul,←sum_const]
      apply sum_le_sum
      intro j J
      obtain ⟨y,Y,rfl⟩ := mem_image.mp J
      simp [f,flag,S,Y]
    apply le_trans (Nat.mul_le_mul_left _ e)
    rw [←mul_assoc,mul_comm _ (P s).card]
    apply (Nat.mul_le_mul_right _ k).trans
    rw [mul_assoc,←pow_add,Nat.add_sub_of_le (by unfold d;omega : s ≤ d)]
  have e : weight d (2^d) (flag n) ≤ ∑ s ∈ bands n, ∑ k ∈ P s, f k := by
    unfold CentralSupport.weight
    rw [total_eq _ _ (distinct ..)]
    let B := (reached d).filter fun k => k.2 ∈ bands n ∧ k.1 ∈ blocked (bits k.2)
    have eq : ∑ k ∈ reached d, f k = ∑ k ∈ B, f k := by
      symm
      apply sum_subset (filter_subset ..)
      intro k K h
      have w : ¬(k.2 ∈ bands n ∧ k.1 ∈ blocked (bits k.2)) := fun j => h (mem_filter.mpr ⟨K,j⟩)
      simp [f,flag,w]
    have sub : B ⊆ (bands n).biUnion P := by
      intro k J
      obtain ⟨_,a,b⟩ := mem_filter.mp J
      exact mem_biUnion.mpr ⟨k.2,a,mem_image.mpr ⟨k.1,b,rfl⟩⟩
    exact eq.le.trans ((sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)).trans
      (sum_biUnion (by
        intro i _ j _ ne
        apply disjoint_left.mpr
        intro x X Y
        obtain ⟨a,_,rfl⟩ := mem_image.mp X
        obtain ⟨b,_,e⟩ := mem_image.mp Y
        exact ne (congrArg Prod.snd e.symm))).le)
  apply (Nat.mul_le_mul_left _ e).trans
  rw [mul_sum]
  apply (sum_le_sum bound).trans
  rw [sum_const,smul_eq_mul]
  apply Nat.mul_le_mul_right
  apply (card_le_card (filter_subset ..)).trans
  rw [Nat.card_Icc]; omega

theorem rare (h : (204*c)^3 ≤ n) (p : 2 ≤ n) :
    4*c*count (100*n) (2^(100*n)) (flag n) ≤ 2^(100*n) := by
  have pc := Nat.two_pow_pos c
  let d := 100*n
  have u := uniform d (2^d) (204*c) (flag n) (by intro k; unfold flag; split <;> omega)
  have w : (204*c)^3 * weight d (2^d) (flag n) ≤ 3^d := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < (n+1)^4 by positivity)
    have a : (204*c)^3*((2*n+1)*6) ≤ (n+1)^4 := by
      apply (Nat.mul_le_mul_right _ h).trans
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le p
      ring_nf
      omega
    rw [mul_left_comm]
    apply (Nat.mul_le_mul_left _ (bill n)).trans
    rw [←mul_assoc (2*n+1),←mul_assoc]
    exact Nat.mul_le_mul_right _ a
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 51*3^d by positivity)
  change 51*3^d*(4*c*count d (2^d) (flag n)) ≤ 51*3^d*2^d
  linarith only [u,Nat.mul_le_mul_right (2^d) w]

def origin (n H : ℕ) := (Ico (2^(100*n)) (2^(100*n)+2^(100*n))).filter fun x =>
  odds x (100*n) ∈ bands n ∧ run x (100*n) ∈ layer (100*n) H (odds x (100*n)) ∧
    run x (100*n) ∉ blocked (bits (odds x (100*n)))

theorem frequent (a : (204*c)^3+100*c+2+2^c ≤ n) (H : ℕ)
    (h : 2^(100*n) ≤ c * FoldShell.sum FoldShell.live (2^(100*n)) (2^(100*n))) :
    2^(100*n) ≤ 4*c*(origin n H).card := by
  have pc := Nat.two_pow_pos c
  let d := 100*n
  let f := fun i => if 2^d+i ∈ origin n H then 1 else 0
  have cnt : OddCharge.bill f (2^d) ≤ (origin n H).card := by
    have eq (m : ℕ) : OddCharge.bill f m = ∑ i ∈ range m, f i := by
      induction m with
      | zero => simp [OddCharge.bill]
      | succ m ih => rw [OddCharge.bill,ih,sum_range_succ]
    rw [eq]
    let P := (range (2^d)).filter fun i => 2^d+i ∈ origin n H
    have v : ∑ i ∈ range (2^d), f i = P.card := by simp [f,P]
    rw [v]
    exact card_le_card_of_injOn (fun i => 2^d+i) (fun _ m => (mem_filter.mp m).2)
      (fun _ _ _ _ e => Nat.add_left_cancel e)
  have sub : count d (2^d) (center c d) ≤
      OddCharge.bill f (2^d) + count d (2^d) (flag n) := by
    unfold count
    rw [←TripleAverage.add]
    apply HubVariance.mono
    intro i I
    let x := 2^d+i
    let s := odds x d
    let y := run x d
    change (if cost d s ≤ 2*c*d then FoldShell.live y else 0) ≤ f i + flag n (y,s)
    split
    · rename_i g
      have t : delta d s ≤ 2*n := by
        by_contra! e
        have u := Nat.mul_self_lt_mul_self e
        unfold CentralSupport.cost at g
        unfold d at g u
        have w : 100*c ≤ n := by omega
        linarith only [u,g,Nat.mul_le_mul_right n w,Nat.zero_le (n*n)]
      unfold delta d at t
      have S : s ∈ bands n := mem_filter.mpr ⟨mem_Icc.mpr (by omega),
        g.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
          ((Nat.le_log2 (by omega : n ≠ 0)).mpr (by omega : 2^c ≤ n))))⟩
      by_cases q : y ∈ blocked (bits s)
      · simp [flag,S,q,FoldShell.live]; split <;> omega
      by_cases w : HeightGain.Safe H y
      · apply (FoldShell.dom H y).trans
        simp [FoldShell.miss,w]
      have v : y ∈ layer d H s := atLayer.mpr
        ⟨(present ..).mpr ⟨i,I,rfl⟩,w⟩
      have p : x ∈ origin n H :=
        mem_filter.mpr ⟨mem_Ico.mpr ⟨Nat.le_add_right _ _,Nat.add_lt_add_left I _⟩,S,v,q⟩
      have j : f i = 1 := if_pos p
      rw [j]
      unfold FoldShell.live
      split <;> omega
    exact Nat.zero_le _
  have p := concentration c d (2^d) (by unfold d;omega) h
  have r := rare (by omega : (204*c)^3 ≤ n) (by omega)
  change 4*c*count d (2^d) (flag n) ≤ 2^d at r
  change 2^d ≤ _
  linarith only [p,r,Nat.mul_le_mul_left c sub,Nat.mul_le_mul_left c cnt]

#print axioms frequent
end
end PooledSource
