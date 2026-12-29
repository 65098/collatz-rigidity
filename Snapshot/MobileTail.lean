-- Lean 4.19.0. Uses MobileCount and PrimitiveTail.
import MobileCount
import PrimitiveTail
namespace MobileTail
open MobileCount MobileOctaves PrimitiveRoots PrimitiveTail FloorVisits OddCharge WordCover
open CrossScale Clock24 Classical

theorem flat (B x n : Nat) : charge 1 B x n ≤ n := by
  unfold charge
  induction n with
  | zero => simp [bill]
  | succ n ih =>
    rw [bill]
    simp only [fee,Nat.mul_one] at *
    split
    next h => rw [Nat.div_eq_of_lt h];omega
    · omega

def Arrive (B n N z i : Nat) := ∃ t≤n, Landing B (N+i) z t

theorem perTarget (B n N z W : Nat) (cap : 2*n≤B) (size : n*(2*N)<B*W) :
    tally (Arrive B n N z) N ≤ (2*W)*(n+1) := by
  let D := fun q i => slot B N z q n 1 (N+i) ∨ slot B N z q n 2 (N+i)
  have a : tally (Arrive B n N z) N ≤ (2*W)*tally (fun _ => True) (n+1) := by
    apply sumCover _ _ D
    · rintro i l ⟨t,b,p⟩
      have e := Competition.oddsBound (N+i) t
      have u : Lane B N z (odds (N+i) t) n t (N+i) :=
        ⟨p,rfl,short p b (by decide : 0<1) (by rw [Nat.mul_one];exact flat _ _ _),by omega,by omega⟩
      have f : 0<B := by by_cases g : B=0; · rw [g,Nat.zero_mul] at size;omega
                         omega
      exact ⟨_,by omega,trivial,chooseLane u cap f⟩
    · intro q _ _
      have g (k : Nat) : tally (fun i => slot B N z q n k (N+i)) N ≤ W :=
        laneBound _ _ _ _ _ _ _ size
      rw [Nat.two_mul]
      apply Nat.le_trans _ (Nat.add_le_add (g 1) (g 2))
      unfold tally
      rw [← TripleAverage.add]
      apply HubVariance.mono
      intro i _
      unfold D bit
      split
      next h =>
        rcases h with p|p
        · rw [if_pos p];omega
        · rw [if_pos p];omega
      · omega
  have f (k : Nat) : tally (fun _ => True) k=k := by
    unfold tally
    induction k with
    | zero => rfl
    | succ k ih => rw [bill,ih];simp [bit]
  rwa [f] at a

def BadCut (B n N l k i : Nat) :=
  ∃ z, Arrive B n N z i ∧ Long (2^l) (9*k) z

theorem transfer (B n N W l k : Nat) (cap : 2*n≤B) (size : n*(2*N)<B*W)
    (level : B<2^l) (depth : 9*k≤l) :
    20^k*tally (BadCut B n N l k) N ≤
    (2*W*(n+1))*(22*(9*k+1)*(19^k*2^l)) := by
  have h : tally (BadCut B n N l k) N ≤ (2*W*(n+1))*tally (Long (2^l) (9*k)) (2^l) := by
    apply sumCover _ _ (Arrive B n N)
    · rintro i _ ⟨z,g,h⟩
      obtain ⟨t,a,p⟩ := g
      exact ⟨z,Nat.lt_of_le_of_lt p.2.1 level,h,t,a,p⟩
    · intro z _ _
      exact perTarget _ _ _ _ _ cap size
  have u := Nat.mul_le_mul_left (20^k) h
  rw [Nat.mul_left_comm (20^k) (2*W*(n+1))] at u
  exact Nat.le_trans u (Nat.mul_le_mul_left _ (late l k depth))
#print axioms perTarget
#print axioms transfer
end MobileTail

namespace MobileTail
open CrossScale Clock24 ChargeLanding FloorVisits FloorRoot GateTest
open PrimitiveTail PrimitiveRoots
theorem rise (u n : Nat) : run u n≤2^n*u := by
  induction n with
  | zero => simp [run]
  | succ n ih =>
    have h := Nat.mul_le_mul_left 2 ih
    rw [run,Nat.pow_succ,Nat.mul_comm _ 2,Nat.mul_assoc]
    unfold T;split <;> omega

-- First hitting time at the root is preserved, even in periodic components.
theorem attach {a z u i n H K : Nat} (e : run u i=z) (p : i≤H)
    (high : 2^H*a<z) (l : Landing a z a n) (k : odds z n=K) :
    Landing a u a (i+n) ∧ K≤odds u (i+n) ∧ odds u (i+n)≤K+H := by
  have h := Competition.oddsBound u i
  rw [splitOdds,e,k]
  refine ⟨⟨by rw [shifted,e,l.1],Nat.le_refl _,?_⟩,by omega,by omega⟩
  intro j b
  by_cases q : i≤j
  · have v := l.2.2 (j-i) (by omega)
    rwa [← e,← shifted,Nat.add_sub_of_le q] at v
  · apply Nat.lt_of_not_ge
    intro r
    have w := rise (run u j) (i-j)
    rw [← shifted,Nat.add_sub_of_le (by omega),e] at w
    exact Nat.not_le_of_gt high (Nat.le_trans w (Nat.mul_le_mul
      (Nat.pow_le_pow_right (by decide) (by omega)) r))

theorem primitiveClock {a z n H K : Nat} (m : Minimum a)
    (unit : z%3≠0) (high : 2^H*a<z) (l : Landing a z a n) (k : odds z n=K)
    (short : ∀ u≤z, ∀ i, run u i=z → i≤H) :
    ∃ u i, Primitive u ∧ u≤z ∧ i≤H ∧ run u i=z ∧ z≤2^H*u ∧
      Landing a u a (i+n) ∧ K≤odds u (i+n) ∧ odds u (i+n)≤K+H := by
  have f : Hits a z := ⟨n,l.1⟩
  have b : Bad z := ⟨by omega,unit,(outside m f unit).1⟩
  obtain ⟨u,v,r,i,e⟩ := findPrimitive b
  have t := short u v i e
  have w := rise u i
  rw [e] at w
  exact ⟨u,i,r,v,t,e,Nat.le_trans w (Nat.mul_le_mul_right u (Nat.pow_le_pow_right (by decide) t)),
    attach e t high l k⟩
#print axioms primitiveClock
end MobileTail
