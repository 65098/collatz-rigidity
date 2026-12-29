import TimedClock
namespace TimedMean
open Finset Classical GridAverage GridSpread GridMoment GridVisit TimedClock
noncomputable section

def bit (J x : ℕ) : ℕ := if visits 32 J x then 1 else 0
def mass (J M : ℕ) := ∑ i ∈ range M, bit J (M+i)
def freq (r N i : ℕ) := samples 32 (limit (N*W r)) r N i

theorem direct (M : ℕ) : (TimedShell.shell M).card ≤ mass (limit M) M := by
  unfold TimedShell.shell mass bit
  rw [←sum_filter,sum_const,smul_eq_mul,mul_one]
  apply card_le_card
  intro i h
  obtain ⟨a,b⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨a,compressed b (by have := mem_range.mp a;omega)⟩

theorem positive : ∃ D L : ℕ, 0<D ∧ ∀ M ≥ L, M ≤ D*mass (limit M) M := by
  obtain ⟨D,L,p,h⟩ := TimedShell.density
  exact ⟨D,L,p,fun M l => (h M l).trans (Nat.mul_le_mul_left _ (direct M))⟩

theorem partition (r N : ℕ) :
    mass (limit (N*W r)) (N*W r) = ∑ i ∈ range N, freq r N i := by
  unfold mass
  rw [blocks]
  have e (i j : ℕ) : N*W r+(i*W r+j) = GridColumn.entry r (N+i) j := by
    unfold GridColumn.entry W;ring
  simp only [e,freq,samples,hits,bit]

theorem mean : ∃ q L : ℕ, 0<q ∧ ∀ r N : ℕ, L ≤ N →
    2*(N*W r) ≤ q*∑ i ∈ range N, freq r N i := by
  obtain ⟨D,L,p,h⟩ := positive
  refine ⟨2*D,L,by omega,?_⟩
  intro r N l
  rw [←partition,mul_assoc]
  exact Nat.mul_le_mul_left 2 (h _ (l.trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))))

theorem obstruction (bad : ∃ x, 0<x ∧ ¬GateTest.Converges x) :
    ∃ A L : ℕ, 0<A ∧ ∀ B r N : ℕ, A ≤ B → L ≤ r → L ≤ N →
      GridColumn.size (B*r) ≤ N → (N*W r)^2 ≤ A*spread N (freq r N) := by
  obtain ⟨q,L,p,h⟩ := mean
  obtain ⟨d,K,u,g⟩ := GridMoment.necessary bad
  refine ⟨6152*d*q+d*q^2,L+K,by positivity,?_⟩
  intro B r N b a n l
  exact (g 32 _ q B r N safe p (by omega) (by omega) (by omega) l (h r N (by omega))).trans
    (Nat.mul_le_mul_right _ (by omega))

theorem sufficient (small : ∀ A L : ℕ, 0<A → ∃ B r N : ℕ, A ≤ B ∧ L ≤ r ∧ L ≤ N ∧
    GridColumn.size (B*r) ≤ N ∧ A*spread N (freq r N) < (N*W r)^2) :
    ∀ x, 0<x → GateTest.Converges x := by
  intro x h
  by_contra e
  obtain ⟨A,L,p,g⟩ := obstruction ⟨x,h,e⟩
  obtain ⟨B,r,N,b,u,v,l,w⟩ := small A L p
  exact w.not_ge (g B r N b u v l)
#print axioms sufficient
end
end TimedMean
