import SyracuseCriterion
namespace LandingFlux
open Finset Classical CrossScale Clock24 NearLanding NearSites PooledSource StoppedVariance
open FloorVisits SyracuseLift NearColumns ColumnKernel
noncomputable section
variable {n k H b c x j s z t : ℕ}

/-- Only arrivals with many odd steps, from a source in its own shell.
    The rescaled source has to pass the original certification filters too. -/
def row (n k H b j s z : ℕ) := (origin (n-j) H).filter fun x =>
  ¬ breach (k/4) x (20*k) ∧ 2^(100*j)*x ∈ origin n H ∧ k ≤ 8*s ∧
    ∃ t ≤ 19*k, Landing (2^b) x z t ∧ odds x t = s

def shifts (k : ℕ) := range (k/200+1)
def gap (n b j : ℕ) := 100*(n-j)-b
def flux (n k H b s z : ℕ) : ℝ :=
  ∑ j ∈ shifts k, ((row n k H b j s z).card:ℝ)/2^(gap n b j)
def source (i k H c : ℕ) := (core i k H c).filter fun x => ¬ breach (k/4) x (20*k)

theorem mass (p : 8 ≤ k) (d : 20*k ≤ 100*n) (a : 40960*c ≤ k)
    (q : 2^(100*n) ≤ 4*c*(origin n H).card) :
    2^(100*n) ≤ 32*c*(source n k H c).card := by
  have h := SyracuseLift.mass (by omega : 2 ≤ k) d (by omega : 160*c ≤ k) q
  let E := (Ico (2^(100*n)) (2^(100*n)+2^(100*n))).filter fun x => breach (k/4) x (20*k)
  have sub : core n k H c ⊆ source n k H c ∪ E := by
    intro x X
    by_cases g : breach (k/4) x (20*k)
    · exact mem_union_right _ (mem_filter.mpr
        ⟨(mem_filter.mp (mem_filter.mp (mem_filter.mp X).1).1).1,g⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨X,g⟩)
  have u : (8*8)*(640*c*k) ≤ 8*(k/4)*(8*(k/4)) := by
    have w : k ≤ 8*(k/4) := by omega
    exact le_trans (b:=k*k) (by linarith only [Nat.mul_le_mul_right k a]) (Nat.mul_le_mul w w)
  have z : E.card*(k/4*(k/4)) ≤ 20*k*2^(100*n) := maximal _ _ _ _ d
  have f : 32*c*E.card ≤ 2^(100*n) := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < 20*k)
    linarith only [z,Nat.mul_le_mul_left E.card u]
  linarith only [h,f,Nat.mul_le_mul_left c ((card_le_card sub).trans (card_union_le ..))]

theorem late (w : 200*j ≤ k) (d : 20*k ≤ 100*n) (B : b ∈ cuts (j+n) k)
    (X : x ∈ source n k H c) (a : Landing (2^b) x z t) (T : t ≤ 19*k) :
    k ≤ 8*odds x t := by
  obtain ⟨U,V⟩ := mem_filter.mp X
  have e := (mem_filter.mp (mem_filter.mp (mem_filter.mp U).1).1).1
  have h := (bounds (by omega : t ≤ 100*n) e).1
  have o : 2^(100*n-t) ≤ 2^b := by
    apply le_trans _ (h.trans (a.1.le.trans a.2.1))
    exact Nat.le_mul_of_pos_left _ (by unfold NearColumns.step;positivity)
  have p := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp o
  have l := (mem_Icc.mp B).2
  have u : CentralSupport.delta t (odds x t) < k/4 :=
    lt_of_not_ge fun g => V ⟨t,by omega,g⟩
  unfold CentralSupport.delta at u
  omega

theorem reached (p : 8 ≤ k) (d : 20*k ≤ 100*n) (e : k*k ≤ n) (w : 200*j ≤ k)
    (big : 2^((A c+1)*(A c+1)) ≤ n) (B : b ∈ cuts (j+n) k)
    (X : x ∈ source n k H c) :
    ∃ s ∈ range (20*k+1), ∃ z ∈ sites (j+n) H k b, x ∈ row (j+n) k H b j s z := by
  obtain ⟨U,V⟩ := mem_filter.mp X
  obtain ⟨l,h⟩ := mem_Icc.mp B
  have u : run x (19*k) ≤ 2^b := (SyracuseReach.descent19 (by omega) d U).trans
    (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨t,f,g⟩ := FloorUnion.least (P:=fun i => run x i ≤ 2^b) ⟨_,u⟩
  have a : Landing (2^b) x (run x t) t :=
    ⟨rfl,f,fun i I => lt_of_not_ge fun y => (g i y).not_gt I⟩
  have o := (mem_filter.mp (mem_filter.mp (mem_filter.mp U).1).1).1
  have high : 2^b < x := (Nat.pow_lt_pow_right (by decide : 1<2)
    (by omega : b < 100*n)).trans_le (mem_Ico.mp o).1
  have clock := g _ u
  have lift := embed e (by omega : 100*j ≤ k) big U
  have lim := Competition.oddsBound x t
  refine ⟨odds x t,mem_range.mpr (by omega),run x t,?_,mem_filter.mpr
    ⟨?_,V,lift,late w d B X a clock,t,clock,a,rfl⟩⟩
  · let r := 100*j
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨?_,f⟩,_,lift,r+t,by unfold r;omega,?_,f,?_⟩
    · cases t with
      | zero => exact (Nat.pow_le_pow_right (by decide) (by omega : b-1 ≤ b)).trans high.le
      | succ t =>
        have q := a.2.2 t (Nat.lt_succ_self _)
        have : 2^b = 2^(b-1)*2 := by rw [←pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ b)]
        rw [run]
        unfold T
        split <;> omega
    · rw [shifted,(zeros r x).1]
    intro i I
    by_cases q : i ≤ r
    · have m := (zeros i (2^(r-i)*x)).1
      rw [←mul_assoc,←pow_add,Nat.add_sub_of_le q] at m
      rw [m]
      exact high.trans_le (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))
    rw [show i=r+(i-r) by omega,shifted,(zeros r x).1]
    exact a.2.2 _ (by omega)
  · rw [Nat.add_sub_cancel_left]
    exact (mem_filter.mp (mem_filter.mp U).1).1

#print axioms reached
end
end LandingFlux
