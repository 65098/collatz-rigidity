import FluxClock
namespace FluxPeak
open Finset Classical NearLanding NearSites LandingFlux FluxTrim FluxLoss FluxClock
noncomputable section
variable {n k H b D C s z R : ℕ}

/-- A single common clock and a single source shell must carry the stated load. -/
def busy (n k H b D R s : ℕ) :=
  (mid n k H b D s).filter fun z => ∃ p ∈ active n k H b s z R,
    2^(gap n b p.1) ≤ 2*D*(2*R+1)*(slab n k H b s z R p.1 p.2).card

def count (n k H b D R : ℕ) := ∑ s ∈ range (20*k+1), (busy n k H b D R s).card

theorem unpaid (d : 42*k ≤ 100*n) (Z : z ∈ mid n k H b D s)
    (v : z ∉ busy n k H b D R s) : 1 ≤ 2*(D:ℝ)*leak n k H b R s z := by
  let U := active n k H b s z R
  let F := block n k H b s z R
  have a (p) (P : p ∈ U) : 2*(D:ℝ)*(2*R+1)*F p ≤ 1 := by
    have f : 2*D*(2*R+1)*(slab n k H b s z R p.1 p.2).card < 2^(gap n b p.1) :=
      lt_of_not_ge fun q => v (mem_filter.mpr ⟨Z,p,P,q⟩)
    unfold F block price
    rw [←mul_div_assoc,div_le_iff₀ (by positivity),one_mul]
    exact_mod_cast f.le
  have u := sum_le_sum a
  rw [←mul_sum,sum_const,nsmul_eq_mul,mul_one] at u
  have q : (U.card:ℝ) ≤ 2*R+1 := by exact_mod_cast size d
  have y : 2*(D:ℝ)*∑ p ∈ U, F p ≤ 1 := by
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 2*R+1)
    linarith only [u,q]
  have h : flux n k H b s z ≤ leak n k H b R s z + ∑ p ∈ U, F p := FluxClock.cover
  linarith only [(mem_filter.mp Z).2.1,y,mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) D)]

theorem compare (d : 42*k ≤ 100*n) :
    (cells n k H b D:ℝ) ≤ count n k H b D R +
      2*(D:ℝ)*∑ s ∈ range (20*k+1), ∑ z ∈ sites n H k b, leak n k H b R s z := by
  unfold cells count
  rw [Nat.cast_sum,Nat.cast_sum,mul_sum,←sum_add_distrib]
  apply sum_le_sum
  intro s _
  let U := mid n k H b D s
  let V := busy n k H b D R s
  let S := sites n H k b
  have sub : U \ V ⊆ S := fun _ Z => (mem_filter.mp (mem_sdiff.mp Z).1).1
  have w : ((U \ V).card:ℝ) ≤ 2*(D:ℝ)*∑ z ∈ S, leak n k H b R s z := by
    rw [mul_sum]
    have e : ((U \ V).card:ℝ) = ∑ _ ∈ U \ V, (1:ℝ) := by simp
    rw [e]
    let f := fun z => 2*(D:ℝ)*leak n k H b R s z
    have t : ∀ z, 0 ≤ f z := by
      intro z
      unfold f leak
      exact mul_nonneg (by positivity) (sum_nonneg fun i _ => div_nonneg (Nat.cast_nonneg _) (by positivity))
    exact (sum_le_sum (s:=U \ V) (f:=fun _ => (1:ℝ)) (g:=f)
      (fun z Z => unpaid d (mem_sdiff.mp Z).1 (mem_sdiff.mp Z).2)).trans
      (sum_le_sum_of_subset_of_nonneg sub (fun z _ _ => t z))
  have e : (U.card:ℝ) ≤ (V.card:ℝ)+(U \ V).card := by
    have h : V ⊆ U := filter_subset ..
    have u := card_sdiff_of_subset h
    exact_mod_cast (show U.card ≤ V.card+(U \ V).card by omega)
  exact e.trans (add_le_add_right w _)

def radius (C D k : ℕ) := (4*C*D+1)*(k.sqrt+1)

theorem absorb (d : 42*k ≤ 100*n) (B : b ∈ cuts n k) (p : 1 ≤ k) :
    4*(C:ℝ)*D*(∑ s ∈ range (20*k+1), ∑ z ∈ sites n H k b, leak n k H b (radius C D k) s z)
      ≤ (20*k+1)*2^b := by
  let R := radius C D k
  have e : 4*C*D*(shifts k).card ≤ R*R := by
    have f : (shifts k).card ≤ k := by unfold shifts;rw [card_range];omega
    unfold R radius
    rw [mul_mul_mul_comm]
    exact Nat.mul_le_mul (by nlinarith) (f.trans (NearCriterion.sq k))
  have f : 4*(C:ℝ)*D*(shifts k).card ≤ (R:ℝ)*R := by exact_mod_cast e
  have g := budget (H:=H) (R:=R) d B
  have y := mul_le_mul_of_nonneg_right f (show (0:ℝ) ≤ 20*k*2^b by positivity)
  have q : 0 < R := by unfold R radius;positivity
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < (R:ℝ)*R)
  have l := mul_le_mul_of_nonneg_left g (show (0:ℝ) ≤ 4*C*D by positivity)
  linarith only [l,y,show 0 ≤ (R:ℝ)*R*2^b by positivity]

theorem extract (d : 42*k ≤ 100*n) (B : b ∈ cuts n k) (p : 1 ≤ k)
    (f : (20*k+1)*2^b ≤ C*cells n k H b D) :
    (20*k+1)*2^b ≤ 2*C*count n k H b D (radius C D k) := by
  have u := absorb (H:=H) (C:=C) (D:=D) d B (by omega)
  have a := mul_le_mul_of_nonneg_left (compare (D:=D) (R:=radius C D k) (H:=H) (b:=b) d)
    (Nat.cast_nonneg (α:=ℝ) C)
  have g : (20*(k:ℝ)+1)*2^b ≤ C*(cells n k H b D:ℝ) := by exact_mod_cast f
  have r : (20*(k:ℝ)+1)*2^b ≤ 2*C*(count n k H b D (radius C D k):ℝ) := by
    linarith only [u,a,g]
  exact_mod_cast r
theorem necessary (bad : ∃ x, 0 < x ∧ ¬GateTest.Converges x) :
    ∃ D C L : ℕ, 0 < C ∧ ∀ n k : ℕ, L < k → k*k+k ≤ n → ∀ H, ∀ b ∈ cuts n k,
      (20*k+1)*2^b ≤ 2*C*count n k H b D (radius C D k) := by
  obtain ⟨D,C,L,p,f⟩ := FluxCriterion.necessary bad
  refine ⟨D,C,L,p,?_⟩
  intro n k l w H b B
  exact extract (by omega) B (by omega) (f n k l w H b B)
#print axioms necessary
end
end FluxPeak
