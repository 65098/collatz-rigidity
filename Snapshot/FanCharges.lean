-- Lean 4.19 / 4.30-rc2. Finite sums only. No density assumptions.
import FreeFanCut
namespace FanCharges
open OddCharge Clock24 CrossScale PrimitiveRoots WordCover Classical

-- b/R pays twice the odd reciprocal 1/(3v), and is capped at one.
def Pays (x n R : Nat) (b : Nat → Nat) :=
  ∀ i<n, b i≤R ∧ (run x i%2=1 → 2*R≤b i*(3*run x i))

theorem linear {x n R : Nat} {b : Nat → Nat} (p : 0<R) (h : Pays x n R b) :
    ∃ q r, bill b n=q*R+r ∧ r<R ∧ R*top x n≤2^q*(R+r)*base x n := by
  induction n with
  | zero => exact ⟨0,0,by simp [bill],p,by simp [top,base,run,odds]⟩
  | succ n ih =>
    obtain ⟨q,r,e,l,g⟩ := ih (fun i t => h i (by omega))
    obtain ⟨u,v⟩ := h n (by omega)
    have f : R*top x (n+1)≤2^q*(R+r+b n)*base x (n+1) := by
      rcases update x n with ⟨_,a,c⟩|⟨o,a,c⟩
      · rw [a,c]
        exact Nat.le_trans g (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega)))
      have z : R*(R+r)≤b n*(3*run x n)*R := by
        rw [Nat.mul_comm]
        exact Nat.le_trans (Nat.mul_le_mul_right R (by omega : R+r≤2*R))
          (Nat.mul_le_mul_right _ (v o))
      have j := Nat.le_trans (Nat.mul_le_mul_right (2^n) z)
        (show b n*(3*run x n)*R*2^n≤b n*3*(2^q*(R+r)*base x n) from by
          apply Nat.le_trans _ (Nat.mul_le_mul_left _ g)
          unfold top;exact Nat.le_of_eq (by ac_rfl))
      have k : R*2^n≤2^q*b n*(3*base x n) := by
        apply Nat.le_of_mul_le_mul_left _ (show 0<R+r by omega)
        exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans j (Nat.le_of_eq (by ac_rfl)))
      rw [a,c,Nat.mul_add R,Nat.mul_add (2^q),Nat.add_mul]
      apply Nat.add_le_add _ k
      rw [Nat.mul_left_comm R 3,Nat.mul_left_comm _ 3]
      exact Nat.mul_le_mul_left _ g
    rw [bill,e]
    by_cases s : r+b n<R
    · exact ⟨q,r+b n,by omega,s,by rwa [← Nat.add_assoc]⟩
    refine ⟨q+1,r+b n-R,by rw [Nat.succ_mul];omega,by omega,Nat.le_trans f ?_⟩
    rw [Nat.pow_succ,Nat.mul_assoc (2^q) 2]
    apply Nat.mul_le_mul_right;apply Nat.mul_le_mul_left;omega

theorem bounded {x n R K : Nat} {b : Nat → Nat} (p : 0<R) (h : Pays x n R b)
    (l : bill b n≤K*R) : top x n≤2^K*base x n := by
  obtain ⟨q,r,e,u,g⟩ := linear p h
  by_cases s : q<K
  · apply Nat.le_of_mul_le_mul_left _ p
    rw [← Nat.mul_assoc,Nat.mul_comm R (2^K)]
    apply Nat.le_trans g
    apply Nat.mul_le_mul_right
    have t := Nat.mul_le_mul_right R (Nat.pow_le_pow_right (by decide : 0<2) s)
    rw [Nat.pow_succ,Nat.mul_assoc] at t
    exact Nat.le_trans (Nat.mul_le_mul_left _ (by omega)) t
  · have := Nat.mul_le_mul_right R (Nat.le_of_not_gt s)
    rw [show r=0 by omega,Nat.add_zero,Nat.mul_comm (2^q),Nat.mul_assoc] at g
    have d : q≤K := Nat.le_of_mul_le_mul_right (by omega : q*R≤K*R) p
    rwa [show q=K by omega,Nat.mul_le_mul_left_iff p] at g

def Cheap (K x n : Nat) := ∃ R b, 0<R ∧ Pays x n R b ∧ bill b n≤K*R

theorem recover {x n K N R W : Nat} (u : x<2*N) (h : Cheap K x n)
    (eq : W*top x n=R*3^(odds x n)) : R≤2^K*(2*N)*W := by
  obtain ⟨D,b,p,v,l⟩ := h
  have t := Nat.mul_le_mul_left W (bounded p v l)
  rw [eq,base] at t
  apply Nat.le_of_mul_le_mul_right _ (show 0<3^(odds x n) from Nat.pow_pos (by decide))
  apply Nat.le_trans t
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right W
    (Nat.mul_le_mul_left (2^K) (Nat.le_of_lt u))))
  exact Nat.le_of_eq (by ac_rfl)

-- Each source is charged once at its chosen actual hit time. No clock separation.
theorem square (P : Nat → Prop) (N R K : Nat) (S W : Nat → Nat)
    (eq : ∀ i<N, P (N+i) → W i*top (N+i) (S i)=R*3^(odds (N+i) (S i))) :
    R*R*tally (fun i => P (N+i)) N ≤
    (2^K*(2*N))*(2^K*(2*N))*bill (fun i => W i*W i) N +
    R*R*tally (fun i => P (N+i) ∧ ¬Cheap K (N+i) (S i)) N := by
  unfold tally
  rw [← TripleAverage.scale,← TripleAverage.scale,← TripleAverage.scale,← TripleAverage.add]
  apply HubVariance.mono
  intro i t
  by_cases h : P (N+i)
  · by_cases c : Cheap K (N+i) (S i)
    · have j := recover (by omega : N+i<2*N) c (eq i t h)
      have k := Nat.mul_le_mul j j
      rw [Nat.mul_mul_mul_comm] at k
      simpa [bit,h,c] using k
    · simp [bit,h,c]
  · simp [bit,h]

#print axioms bounded
#print axioms recover
#print axioms square
end FanCharges
