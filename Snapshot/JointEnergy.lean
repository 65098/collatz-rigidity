import TernaryEnergy
import TernaryBand
import FirstClock
namespace JointEnergy
open CrossScale Clock24 OddCharge TernaryEnergy TernaryBand FirstClock
open FoldShell HeightGain
-- Same absolute clock on a nonrepeating spine forces equal original heights.
theorem rigidity (x b c s r t u i j : Nat)
    (free : ∀ k l,run x k=run x l → k=l)
    (p : Fresh x b s t) (q : Fresh x c r u)
    (a : Shell i b) (g : Shell j c) (e : run b i=run c j) :
    i=j ∧ odds b i=odds c j ∧ s=r ∧ (t<u → u≤i) := by
  have w := depth a g e
  have h := clock x b c s r t u i j free p q e
  subst j
  have y := nested e (t+u)
  have k : odds b (i+(t+u))=odds c (i+(t+u)) := by
    rw [ChargeLanding.splitOdds,ChargeLanding.splitOdds c,w,e]
  have z (b s t m : Nat) (h : Fresh x b s t) (v : t≤m) :
      odds b m+s=odds x m := by
    rw [← Nat.add_sub_of_le v,ChargeLanding.splitOdds,ChargeLanding.splitOdds x,h.1.1]
    have := h.1.2
    omega
  have l := z b s t (i+(t+u)) p (by omega)
  have m := z c r u (i+(t+u)) q (by omega)
  exact ⟨rfl,w,by omega,fun h => ordered _ _ _ _ _ _ _ _ p q h e⟩

theorem gate (z d e : Nat) (h : d≤e) (a : ¬Safe (2^(e+1)) z) :
    ¬Safe (2^(d+1)) z :=
  fun f => a (monoHeight (Nat.pow_le_pow_right (by decide) (by omega)) f)

theorem young (a b x : Nat) : 2*a*b*x ≤ a*a + b*b*(x*x) := by
  rw [Nat.mul_assoc (2*a),show b*b*(x*x)=b*x*(b*x) by ac_rfl]
  exact cs _ _

theorem subsetMass (n : Nat) (m f w : Nat → Nat)
    (p : ∀ i<n, m i ≤ w i * f i) (q : ∀ i<n, w i≤1) :
    bill m n * bill m n ≤ bill w n * E f n := by
  have t (a b k : Nat) (h : k≤n) :
      2*a*b*bill m k ≤ a*a*bill w k + b*b*E f k := by
    unfold E
    induction k with
    | zero => simp [bill]
    | succ k ih =>
      have s := ih (by omega)
      have u := p k (by omega)
      have v := q k (by omega)
      have l : 2*a*b*m k ≤ a*a*w k + b*b*sq f k := by
        rcases (show w k=0 ∨ w k=1 by omega) with e|e
        · rw [e,Nat.zero_mul] at u
          simp [show m k=0 by omega]
        · rw [e,Nat.one_mul] at u
          rw [e,Nat.mul_one]
          exact Nat.le_trans (Nat.mul_le_mul_left _ u) (young a b (f k))
      rw [bill,bill,bill,Nat.mul_add,Nat.mul_add,Nat.mul_add]
      omega
  by_cases g : 0<bill w n
  · have a := t (bill m n) (bill w n) n (by omega)
    generalize bill m n = M at *
    generalize bill w n = W at *
    rw [show 2*M*W*M=2*(W*(M*M)) by ac_rfl,Nat.mul_comm (M*M) W,Nat.mul_assoc W W] at a
    apply Nat.le_of_mul_le_mul_left _ g
    omega
  have a := t (bill m n) 1 n (by omega)
  rw [show bill w n=0 by omega,Nat.mul_zero,Nat.mul_one] at a
  have u := t (E f n+1) 1 n (by omega)
  rw [show bill w n=0 by omega,Nat.mul_zero,Nat.mul_one] at u
  by_cases h : bill m n=0
  · simp [h]
  have := Nat.le_mul_of_pos_right (2*(E f n+1)) (show 0<bill m n by omega)
  omega

theorem twoPeriods {n : Nat} {f : Nat → Nat} (p : Per n f) :
    E (fun i => f (n+i)) (2*n) = 2*E f n := by
  have g : (fun i => f (n+i))=f := by funext i; rw [Nat.add_comm,p]
  rw [g]
  unfold E
  have v := perSq p
  have t (k : Nat) : bill (sq f) (n+k) = bill (sq f) n + bill (sq f) k := by
    induction k with
    | zero => simp [bill]
    | succ k ih => rw [← Nat.add_assoc,bill,ih,bill,Nat.add_comm n k,v];omega
  rw [Nat.two_mul,t,Nat.two_mul]

-- m is the pooled endpoint mass in common integer units, f is the odd-word majorant.
theorem joint {n : Nat} {f : Nat → Nat} (p : Per n f) (m w : Nat → Nat)
    (dom : ∀ i<2*n, m i ≤ w i * (2*f (n+i))) (q : ∀ i<2*n, w i≤1) :
    bill m (2*n) * bill m (2*n) ≤ 8*bill w (2*n)*E f n := by
  have t := subsetMass (2*n) m (fun i => 2*f (n+i)) w dom q
  have g : E (fun i => 2*f (n+i)) (2*n)=4*E (fun i => f (n+i)) (2*n) := by
    unfold E
    rw [← TripleAverage.scale]
    apply congrArg (fun h => bill h (2*n))
    funext i
    simp only [sq]
    rw [show 4=2*2 by decide];ac_rfl
  rw [g,twoPeriods p] at t
  exact Nat.le_trans t (Nat.le_of_eq (by rw [show 8=4*2 by decide];ac_rfl))
#print axioms rigidity
#print axioms joint
end JointEnergy
