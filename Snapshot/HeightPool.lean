import JointEnergy
namespace HeightPool
open CrossScale Clock24 OddCharge WordCover HeightGain TernaryEnergy
open Classical
noncomputable def mult (z d : Nat) :=
  bill (fun i => bit (run (2^d+i) d=z)) (2^d)
noncomputable def fresh (z d : Nat) :=
  bill (fun i => bit (run (2^(d+1)+2*i+1) (d+1)=z)) (2^d)

theorem doubling (z d : Nat) : mult z (d+1)=mult z d + fresh z d := by
  have a (i : Nat) : run (2^(d+1)+2*i) (d+1)=run (2^d+i) d := by
    rw [Nat.add_comm d 1,shifted,Nat.add_comm 1 d,Nat.pow_succ,
      show run (2^d*2+2*i) 1=2^d+i by simp [run,T];omega]
  have t (k : Nat) : bill (fun i => bit (run (2^(d+1)+i) (d+1)=z)) (2*k) =
      bill (fun i => bit (run (2^d+i) d=z)) k +
      bill (fun i => bit (run (2^(d+1)+2*i+1) (d+1)=z)) k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Nat.mul_succ,bill,bill,ih,bill,bill,a,← Nat.add_assoc (2^(d+1))]
      omega
  have r : 2^(d+1)=2*2^d := by rw [Nat.pow_succ,Nat.mul_comm]
  unfold mult fresh
  exact (congrArg (bill (fun i => bit (run (2^(d+1)+i) (d+1)=z))) r).trans (t _)

def pool (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | d+1 => 2*pool f d + f d

theorem exactPool (z k : Nat) (p : 1<z) :
    pool (fun d => mult z (d+1)) k + mult z k = 2*pool (fresh z) k := by
  induction k with
  | zero =>
    have h : 1≠z := by omega
    simp [mult,pool,bill,bit,run,h]
  | succ k ih => rw [pool,pool,doubling];omega

noncomputable def weight (z lo k : Nat) :=
  pool (fun d => if lo≤d+1 ∧ ¬Safe (2^(d+2)) z then mult z (d+1) else 0) k

theorem cap (z lo k : Nat) (p : 1<z) :
    weight z lo k ≤ bit (¬ Safe (2^(lo+1)) z)*(2*pool (fresh z) k) := by
  by_cases h : Safe (2^(lo+1)) z
  · have t : weight z lo k = 0 := by
      unfold weight
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [pool,ih]
        split
        · rename_i g
          exact False.elim (JointEnergy.gate z lo (k+1) g.1 g.2 h)
        · rfl
    rw [t];omega
  · have t : weight z lo k ≤ pool (fun d => mult z (d+1)) k := by
      unfold weight
      induction k with
      | zero => exact Nat.le_refl _
      | succ k ih => rw [pool,pool];split <;> omega
    have f := exactPool z k p
    simp [bit,h];omega

theorem total (n lo k : Nat) (p : 1<n) (f : Nat → Nat) (per : Per n f)
    (major : ∀ i<2*n, pool (fresh (n+i)) k ≤ f (n+i)) :
    let m := bill (fun i => weight (n+i) lo k) (2*n)
    m*m ≤ 8*bill (fun i => bit (¬ Safe (2^(lo+1)) (n+i))) (2*n)*E f n := by
  apply JointEnergy.joint per
  · intro i h
    exact Nat.le_trans (cap _ _ _ (by omega)) (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 (major i h)))
  · intro i _
    unfold bit;split <;> omega
#print axioms doubling
#print axioms exactPool
#print axioms total
end HeightPool
