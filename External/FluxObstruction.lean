import FluxHeight
namespace FluxObstruction
open Finset Classical NearLanding NearSites LandingFlux FluxTrim FluxSites
open CrossScale Clock24 WordClasses CentralSupport PooledSource PortResidualBand
open HeightGain PortResidualMask DensityDescent
noncomputable section
variable {n k H : ℕ}

theorem full (a : 204^3+100+4 ≤ n) (low : H < 3^(49*n)) :
    2^(100*n) ≤ 4*(origin n H).card := by
  let d := 100*n
  let U := range (2^d)
  let f := fun i => if 2^d+i ∈ origin n H then 1 else 0
  let g := fun i => flag n (key d (2^d+i))
  let w := fun i => CentralSupport.cost d (odds (2^d+i) d)
  have cnt : ∑ i ∈ U, f i ≤ (origin n H).card := by
    let V := U.filter fun i => 2^d+i ∈ origin n H
    have v : ∑ i ∈ U, f i = V.card := by simp [f,V]
    rw [v]
    exact card_le_card_of_injOn (fun i => 2^d+i) (fun _ m => (mem_filter.mp m).2)
      (fun _ _ _ _ e => Nat.add_left_cancel e)
  have eq (v : ℕ → ℕ) (m : ℕ) : OddCharge.bill v m = ∑ i ∈ range m, v i := by
    induction m with
    | zero => simp [OddCharge.bill]
    | succ m ih => rw [OddCharge.bill,ih,sum_range_succ]
  have v : ∑ i ∈ U, w i = d*2^d := by rw [show U=range (2^d) from rfl,←eq];exact variance ..
  have u : 4*(∑ i ∈ U, g i) ≤ 2^d := by
    rw [show U=range (2^d) from rfl,←eq]
    exact rare (c:=1) (n:=n) (by omega) (by omega)
  have one (i) (I : i ∈ U) : 2*d ≤ 2*d*(f i + g i)+w i := by
    let x := 2^d+i
    let s := odds x d
    let y := run x d
    have l := mem_range.mp I
    by_cases t : CentralSupport.cost d s ≤ 2*d
    · have z : delta d s ≤ 2*n := by
        by_contra! e
        have h := Nat.mul_self_lt_mul_self e
        unfold CentralSupport.cost d at t
        nlinarith
      unfold delta d at z
      have S : s ∈ bands n := mem_filter.mpr ⟨mem_Icc.mpr (by omega),by
        have r : 1 ≤ n.log2 := (Nat.le_log2 (by omega : n ≠ 0)).mpr (by omega)
        apply t.trans
        exact Nat.mul_le_mul_right _ (by omega)⟩
      by_cases q : y ∈ blocked (bits s)
      · have j : g i = 1 := if_pos ⟨S,q⟩
        rw [j,mul_add,mul_one];omega
      have shell : TernaryBand.Shell d x := by unfold TernaryBand.Shell x;omega
      have r := (TernaryBand.band shell).1
      have hi : H < y := (low.trans_le (Nat.pow_le_pow_right (by decide : 0<3)
        (mem_Icc.mp (mem_filter.mp S).1).1)).trans_le r
      have no : ¬Safe H y := by
        rintro ⟨j,_,p⟩
        exact hi.not_ge (p 0 (Nat.zero_le _))
      have hit : y ∈ layer d H s := atLayer.mpr ⟨(present ..).mpr ⟨i,l,rfl⟩,no⟩
      have m : x ∈ origin n H := mem_filter.mpr
        ⟨mem_Ico.mpr ⟨shell.1,Nat.add_lt_add_left l _⟩,S,hit,q⟩
      have j : f i = 1 := if_pos m
      rw [j,mul_add,mul_one];omega
    exact (le_of_not_ge t).trans (Nat.le_add_left ..)
  have h := sum_le_sum one
  rw [sum_const,smul_eq_mul,show U.card=2^d from card_range _,sum_add_distrib,←mul_sum,
    sum_add_distrib,v] at h
  have p : 0 < d := by unfold d;omega
  apply Nat.le_of_mul_le_mul_left _ p
  change d*2^d ≤ _
  linarith only [h,Nat.mul_le_mul_left d cnt,Nat.mul_le_mul_left d u]

/-- With the certification height below every central image, even the refined
    census has positive density. This uses no hypothesis of nonconvergence. -/
theorem denseLow :
    ∃ D C L : ℕ, ∀ n k : ℕ, L < k → k*k+k ≤ n →
      ∀ H < 3^(49*(n-k)), ∀ b ∈ cuts n k,
      2^b ≤ 4*C*(selected n k H b D C).card := by
  obtain ⟨D,m,g,a,e⟩ := FluxCriterion.choose 128000 (by decide)
  let J := (SyracuseLift.A 1+1)*(SyracuseLift.A 1+1)
  refine ⟨D,2*128000*D,204^3+100+4+40960+2^J,?_⟩
  intro n k l v H low b B
  have pos := Nat.two_pow_pos J
  have t : k ≤ k*k := Nat.le_mul_of_pos_right k (by omega)
  have d : 42*k ≤ 100*n := by omega
  have f (i) (u : i ≤ n) (w : n ≤ i+k) :
      2^(100*i) ≤ 32*1*(source i k H 1).card := by
    have y : H < 3^(49*i) := low.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    exact LandingFlux.mass (by omega) (by omega) (by omega) (full (by omega) y)
  have big : 2^J+k ≤ n := by omega
  have h := FluxFloor.floor (by omega) d v big B f
  have q : (20*(k:ℝ)+1)*2^b ≤ ((128000:ℕ):ℝ)*FluxFloor.total n k H b := by
    simpa using h
  exact FluxSites.dense (FluxPeak.extract d B (by omega)
    (FluxCriterion.extract d B g a e q))
#print axioms full
#print axioms denseLow
end
end FluxObstruction
