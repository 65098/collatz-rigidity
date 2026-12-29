import FluxPrice
namespace FluxFloor
open Finset Classical NearLanding NearSites PooledSource LandingFlux SyracuseLift
noncomputable section
variable {n k H b c j : ℕ}

def total (n k H b : ℕ) := ∑ s ∈ range (20*k+1), ∑ z ∈ sites n H k b, flux n k H b s z

theorem charge (p : 8 ≤ k) (d : 20*k ≤ 100*n) (e : k*k ≤ n) (w : 200*j ≤ k)
    (big : 2^((A c+1)*(A c+1)) ≤ n) (B : b ∈ cuts (j+n) k)
    (h : 2^(100*n) ≤ 32*c*(source n k H c).card) :
    (2:ℝ)^b ≤ 32*c*∑ s ∈ range (20*k+1), ∑ z ∈ sites (j+n) H k b,
      ((row (j+n) k H b j s z).card:ℝ)/2^(gap (j+n) b j) := by
  have sub : source n k H c ⊆ (range (20*k+1)).biUnion fun s =>
      (sites (j+n) H k b).biUnion fun z => row (j+n) k H b j s z := by
    intro x X
    obtain ⟨s,S,z,Z,Y⟩ := reached p d e w big B X
    exact mem_biUnion.mpr ⟨s,S,mem_biUnion.mpr ⟨z,Z,Y⟩⟩
  have u := h.trans (Nat.mul_le_mul_left _ (((card_le_card sub).trans card_biUnion_le).trans
    (sum_le_sum fun _ _ => card_biUnion_le)))
  simp_rw [←sum_div]
  unfold gap
  rw [Nat.add_sub_cancel_left,←mul_div_assoc,le_div_iff₀ (by positivity),←pow_add,
    Nat.add_sub_of_le (show b ≤ 100*n from by have := (mem_Icc.mp B).2;omega)]
  exact_mod_cast u

theorem floor (p : 8 ≤ k) (d : 42*k ≤ 100*n) (e : k*k+k ≤ n)
    (big : 2^((A c+1)*(A c+1))+k ≤ n) (B : b ∈ cuts n k)
    (h : ∀ i, i ≤ n → n ≤ i+k → 2^(100*i) ≤ 32*c*(source i k H c).card) :
    (20*(k:ℝ)+1)*2^b ≤ 128000*c*total n k H b := by
  have one (j) (J : j ∈ shifts k) : (2:ℝ)^b ≤
      32*c*∑ s ∈ range (20*k+1), ∑ z ∈ sites n H k b, ((row n k H b j s z).card:ℝ)/2^(gap n b j) := by
    have u := mem_range.mp J
    have y : j+(n-j)=n := by omega
    have f := charge (H:=H) (j:=j) (n:=n-j) (c:=c) (b:=b) p
      (by omega) (by omega) (by omega) (by omega) (by rw [y];exact B)
      (h _ (by omega) (by omega))
    rw [y] at f
    exact f
  have o := sum_le_sum one
  rw [sum_const,show (shifts k).card=k/200+1 from card_range _,nsmul_eq_mul,←mul_sum,sum_comm] at o
  have v : ((k/200+1:ℕ):ℝ)*2^b ≤ 32*c*total n k H b := by
    apply o.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact sum_le_sum fun s _ => sum_comm.le
  have a : 20*(k:ℝ)+1 ≤ 4000*((k/200+1:ℕ):ℝ) := by
    exact_mod_cast (show 20*k+1 ≤ 4000*(k/200+1) by omega)
  linarith only [v,mul_le_mul_of_nonneg_right a (by positivity : 0 ≤ (2:ℝ)^b)]

theorem necessary (bad : ∃ x, 0 < x ∧ ¬GateTest.Converges x) :
    ∃ C L : ℕ, 0 < C ∧ ∀ n k : ℕ, L < k → k*k+k ≤ n → ∀ H, ∀ b ∈ cuts n k,
      (20*(k:ℝ)+1)*2^b ≤ C*total n k H b := by
  obtain ⟨c,L,h⟩ := CollatzDensity.shellDensity bad
  have uc : 0 < c := by
    have u := h (L+1) (by omega)
    by_contra! f
    rw [show c=0 by omega,zero_mul] at u
    omega
  refine ⟨128000*c,L+(204*c)^3+100*c+2+2^c+40960*c+8+
    2^((A c+1)*(A c+1)),by positivity,?_⟩
  intro n k a e H b B
  have pc := Nat.two_pow_pos c
  have pc2 := Nat.two_pow_pos ((A c+1)*(A c+1))
  have r : k ≤ k*k := Nat.le_mul_of_pos_right k (by omega)
  have f (i) (u : i ≤ n) (w : n ≤ i+k) :
      2^(100*i) ≤ 32*c*(source i k H c).card := by
    have big : 100*i < 2^(100*i) := Nat.lt_two_pow_self
    exact LandingFlux.mass (by omega) (by omega) (by omega)
      (frequent (by omega : (204*c)^3+100*c+2+2^c ≤ i) H (h _ (by omega)))
  push_cast
  exact floor (by omega) (by omega) e (by omega) B f
#print axioms necessary
end
end FluxFloor
