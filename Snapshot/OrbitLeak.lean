-- Lean 4.19 / 4.30-rc2. Dyadic lifting of the one-sided mismatch count.
import OrbitMix
import OrbitPower
namespace OrbitLeak
open OrbitMix GateTest PrimitiveRoots OrbitTurn OrbitWindows OrbitPower Classical WordCover OddCharge

def Up (N t : Nat) := N≤t ∧ t%2=0 ∧ ¬Converges t ∧ Converges (t+1)
noncomputable def born (N : Nat) := tally (Up N) (2*N)
noncomputable def mass (N L : Nat) := tally (Leak N L) (2*N)

theorem step (N L : Nat) : mass (2*N) (2*L) ≤ 2*mass N L+born (2*N) := by
  have aux (k : Nat) : tally (Leak (2*N) (2*L)) (2*k) ≤
      2*tally (Leak N L) k+tally (Up (2*N)) (2*k) := by
    induction k with
    | zero => simp [tally,bill]
    | succ k ih =>
      have loc :
          bit (Leak (2*N) (2*L) (2*k)) + bit (Leak (2*N) (2*L) (2*k+1)) ≤
          2*bit (Leak N L k)+bit (Up (2*N) (2*k)) := by
        have a : Converges (2*k) ↔ Converges k := OrbitAnchor.shift k 1
        have z : (2*k)/(2*L)=k/L := by rw [← Nat.div_div_eq_div_mul,Nat.mul_div_cancel_left _ (by decide)]
        have w : (2*k+1)/(2*L)=k/L := by rw [← Nat.div_div_eq_div_mul,show (2*k+1)/2=k by omega]
        have v : 2*N≤2*k ↔ N≤k := by omega
        have r : 2*N≤2*k+1 ↔ N≤k := by omega
        simp only [Leak,Up,z,w,v,r,a,show 2*k%2=0 by omega,true_and]
        unfold bit
        split <;> split <;> split <;> try omega
        rename_i f h z
        exact False.elim (z ⟨h.1,fun t => f ⟨h.1,t,h.2.2⟩,h.2.1⟩)
      rw [Nat.mul_succ]
      change tally _ (2*k) + bit (Leak _ _ (2*k)) + bit (Leak _ _ (2*k+1)) ≤
        2*(tally (Leak N L) k+bit (Leak N L k))+
        (tally _ (2*k)+bit (Up _ (2*k))+bit (Up _ (2*k+1)))
      omega
  exact aux (2*N)

theorem born_le (N : Nat) : born N ≤ 2*shell N+1 := by
  have h : born N ≤ tally (fun t => N≤t ∧ Change t) (2*N) := by
    apply HubVariance.mono
    intro t _
    by_cases p : Up N t
    · have g : N≤t ∧ Change t := ⟨p.1,fun q => p.2.2.1 (q.mpr p.2.2.2)⟩
      simp [bit,g,p]
    simp [bit,p]
  have w := orient N (2*N)
  have b : bit (Converges (2*N))≤1 := by unfold bit;split <;> omega
  unfold shell
  omega

noncomputable def debt (K : Nat) : Nat → Nat
  | 0 => 0
  | d+1 => 2*debt K d + born (2^(d+1)*K)

theorem carry (K d : Nat) : mass (2^d*K) (2^d) ≤ debt K d := by
  induction d with
  | zero =>
    simp only [debt,Nat.pow_zero,Nat.one_mul,mass,tally]
    have z (m : Nat) : bill (fun i => bit (Leak K 1 i)) m=0 := by
      induction m with
      | zero => rfl
      | succ m ih => rw [bill,ih];simp [Leak,bit]
    rw [z];exact Nat.le_refl _
  | succ d ih =>
    rw [debt,Nat.pow_succ',Nat.mul_assoc]
    exact Nat.le_trans (step _ _) (Nat.add_le_add_right (Nat.mul_le_mul_left _ ih) _)

theorem force {N q R K d c : Nat} (net : TurnBudget.Net N q R) (eq : N=2^d*K)
    (size : 2*R<2^d) (big : 2≤N) (small : q≤64*K)
    (yes : N≤c*tally (fun x => Converges (N+x)) N)
    (no : K≤c*tally (fun y => ¬Converges (K+y)) K) :
    N ≤ c*(384*c*debt K d + 6*q*(6*TurnBudget.B N+3)) := by
  have h := OrbitMix.bound net eq size big small yes no
  have w : mass N (2^d)≤debt K d := by rw [eq];exact carry K d
  exact Nat.le_trans h (Nat.mul_le_mul_left c
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ w) _))
#print axioms force
end OrbitLeak
