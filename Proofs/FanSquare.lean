import FanActual
import Proofs.FirstBudget

namespace FanSquare
open SpineFan PortMinimum FloorRoot PrimitiveRoots FirstBudget FanActual PairDelay
open OddCharge WordCover Classical

/-- A first hit is directional, but both sources visit its value. -/
theorem product {a j u B : Nat} (mn : Min a j u) (gap : 3*B+1<2*u) (D E : Nat) :
    Mass (2^j*a) D E ≤ tally (fun i => HighMinimum a B (2^D+i)) (2^D) *
      tally (fun i => HighMinimum a B (2^E+i)) (2^E) := by
  have hi {x : Nat} (p : Hits (2^j*a) x) : HighMinimum a B x :=
    ⟨a,j,u,⟨0,rfl⟩,mn,p,.inr gap⟩
  unfold Mass pairs tally
  rw [Nat.mul_comm (bill _ _),← TripleAverage.scale]
  apply HubVariance.mono
  intro i _
  rw [Nat.mul_comm (bill _ _),← TripleAverage.scale]
  apply HubVariance.mono
  intro v _
  by_cases s : Hit (2^j*a) (2^D+i) (2^E+v)
  · obtain ⟨t,f,e⟩ := s
    have l := hi (x:=2^D+i) ⟨t,e⟩
    have r := hi (x:=2^E+v) (e ▸ f.1)
    simp [bit,l,r]
    split <;> omega
  · simp [bit,s]

theorem square (a D k m T B W l : Nat) (pos : 0<a)
    (p : 2≤k) (dep : m*(k-1)+9*k≤D+1) (time : T=m*(9*k))
    (cap : 2*T<2^(D+1-m*(k-1))) (cut : 2^(D+1-m*(k-1))≤B+1)
    (size : T*(2*2^D)<B*W) (level : B<2^l) (h : 9*k≤l)
    {j u : Nat} (mn : Min a j u) (gap : 3*B+1<2*u) :
    (20^k)^2*Mass (2^j*a) D D ≤ (cost D k m T B W l)^2 := by
  have b := FanActual.minimum a D k m T B W l pos p dep time cap cut size level h
  apply Nat.le_trans (Nat.mul_le_mul_left _ (product mn gap D D))
  rw [← Nat.pow_two (tally _ _),← Nat.mul_pow]
  exact Nat.pow_le_pow_left b 2

theorem force (a D k m T B W l : Nat) (pos : 0<a)
    (p : 2≤k) (dep : m*(k-1)+9*k≤D+1) (time : T=m*(9*k))
    (cap : 2*T<2^(D+1-m*(k-1))) (cut : 2^(D+1-m*(k-1))≤B+1)
    (size : T*(2*2^D)<B*W) (level : B<2^l) (h : 9*k≤l)
    {j u : Nat} (mn : Min a j u) (gap : 3*B+1<2*u)
    {C : Nat} (many : 2^D*2^D<C*Mass (2^j*a) D D) :
    (20^k*2^D)^2<C*(cost D k m T B W l)^2 := by
  have b := square a D k m T B W l pos p dep time cap cut size level h mn gap
  apply Nat.lt_of_lt_of_le _ (Nat.mul_le_mul_left C b)
  rw [Nat.mul_pow,Nat.pow_two (2^D),Nat.mul_left_comm C]
  exact Nat.mul_lt_mul_of_pos_left many (Nat.pow_pos (Nat.pow_pos (by decide)))

end FanSquare
