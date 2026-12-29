import GridCriterion
namespace GridVisit
open Finset Classical GateTest GridColumn GridAverage GridSpread CrossScale
noncomputable section

def visits (m J y : ℕ) := ∃ t ≤ J, 0 < run y t ∧ run y t < m
def hits (m J r y : ℕ) := ∑ v ∈ range (W r), if visits m J (entry r y v) then 1 else 0
def shortfall (m J q r y : ℕ) := W r - q*hits m J r y
def deficit (m J q r N : ℕ) := ∑ i ∈ range N, shortfall m J q r (N+i)
def checked (m : ℕ) := ∀ y, 0<y → y<m → Converges y

theorem sound {m J y : ℕ} (c : checked m) (v : visits m J y) : Converges y := by
  obtain ⟨t,_,p,h⟩ := v
  change ∃ j, run y j=1
  rw [WordCover.reach y t]
  exact c _ p h

theorem cap {m : ℕ} (c : checked m) (J r y : ℕ) :
    hits m J r y + countBad r y ≤ W r := by
  unfold hits countBad
  rw [←sum_add_distrib]
  apply le_trans _ (show (∑ _ ∈ range (W r), (1:ℕ)) ≤ W r by simp)
  apply sum_le_sum
  intro v _
  by_cases h : visits m J (entry r y v)
  · simp [h,sound c h]
  · rw [if_neg h]
    split <;> omega

theorem localBound {m : ℕ} (c : checked m) (J q r y : ℕ) :
    W r*countBad r y ≤ q*(countBad r y*(W r-countBad r y)) + W r*shortfall m J q r y := by
  have p := cap c J r y
  have g : W r ≤ q*(W r-countBad r y)+shortfall m J q r y := by
    have t := Nat.mul_le_mul_left q (show hits m J r y ≤ W r-countBad r y by omega)
    unfold shortfall;omega
  linarith only [Nat.mul_le_mul_right (countBad r y) g,
    Nat.mul_le_mul_right (shortfall m J q r y) (bounded r y)]

theorem upper {T m r B N : ℕ} (u : FuseTime.Ready T) (p : 0<r) (k : FuseWarm.K T+51 ≤ r)
    (z : 2 ≤ B) (a : size (B*r) ≤ N) (c : checked m) (J q : ℕ) :
    B*(∑ i ∈ range N, rows N r i) ≤ 3076*q*(N*W r) + B*deficit m J q r N := by
  have l : FuseCount.line (fun i => N+i) := ⟨N,1,rfl,by simp⟩
  have g := mixed l u p k z a
  have t := sum_le_sum (s:=range N) fun i _ => localBound c J q r (N+i)
  rw [sum_add_distrib,←mul_sum,←mul_sum,←mul_sum] at t
  apply Nat.le_of_mul_le_mul_left _ (show 0 < W r from Nat.two_pow_pos _)
  unfold deficit rows
  linarith only [Nat.mul_le_mul_left B t,Nat.mul_le_mul_left q g]

theorem necessary (bad : ∃ x, 0<x ∧ ¬Converges x) :
    ∃ d L : ℕ, 0<d ∧ ∀ m J q B r N : ℕ, checked m → 0<q → 6152*d*q ≤ B →
      L ≤ r → L ≤ N → size (B*r) ≤ N → N*W r ≤ 2*d*deficit m J q r N := by
  obtain ⟨T,u⟩ := FuseTime.ready
  obtain ⟨d,L,e⟩ := BoundaryDensity.both bad
  have pos : 0<d := by
    have t := (e (L+1) (by omega)).2
    by_contra! v
    rw [show d=0 by omega,zero_mul] at t
    omega
  obtain ⟨z,k⟩ := exists_nat_gt (FuseWarm.K T+51)
  refine ⟨d,L+z+1,pos,?_⟩
  intro m J q B r N h j b a c l
  have nw : L ≤ N*W r := (show L ≤ N by omega).trans
    (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
  have p := (e _ nw).2
  rw [(partition N r).1] at p
  have K := k.le.trans (Nat.cast_le.mpr (show z ≤ r by omega))
  have y : 2 ≤ B := by nlinarith
  have v := upper u (by omega : 0<r) K y l h J q
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0<B)
  linarith only [Nat.mul_le_mul_left B p,Nat.mul_le_mul_right (N*W r) b,Nat.mul_le_mul_left d v]

theorem sufficient (small : ∀ d L : ℕ, 0<d → ∃ m J q B r N : ℕ, checked m ∧ 0<q ∧
    6152*d*q ≤ B ∧ L ≤ r ∧ L ≤ N ∧ size (B*r) ≤ N ∧
    2*d*deficit m J q r N < N*W r) : ∀ x, 0<x → Converges x := by
  intro x h
  by_contra f
  obtain ⟨d,L,p,v⟩ := necessary ⟨x,h,f⟩
  obtain ⟨m,J,q,B,r,N,c,j,b,a,w,l,g⟩ := small d L p
  exact g.not_ge (v m J q B r N c j b a w l)
#print axioms sufficient
end
end GridVisit
