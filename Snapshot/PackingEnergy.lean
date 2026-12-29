import Proofs.ClassMass
import SeedMass
namespace PackingEnergy
open CrossScale Clock24 OddCharge WordCover WordClasses
open Classical
def charge (d x : Nat) := 3^odds x d + 2*loss x d

theorem gap (d x y : Nat) (lt : x<y) (h : key d x = key d y) :
    loss y d + 3^odds x d ≤ loss x d := by
  obtain ⟨a,b⟩ := (same _ _ _).mpr h
  have l := Nat.mul_le_mul_left (3^odds x d) (show x+1 ≤ y by omega)
  rw [Nat.mul_succ] at l
  have g := ordered y d
  unfold loss top base at *
  rw [a,b] at *
  omega

theorem triangular (d b n : Nat) (k : Key) (R : Nat)
    (p : ∀ i<n, key d (b+i)=k → R≤loss (b+i) d) :
    3^k.2 * (size d b n k)^2 + 2*R*size d b n k ≤ mass d b n (charge d) k := by
  induction n generalizing R with
  | zero => simp [size,mass,bill]
  | succ n ih =>
    have cnt : size d b (n+1) k = size d b n k + (if key d (b+n)=k then 1 else 0) := rfl
    have cost : mass d b (n+1) (charge d) k = mass d b n (charge d) k +
        (if key d (b+n)=k then charge d (b+n) else 0) := rfl
    rw [cnt,cost]
    by_cases e : key d (b+n)=k
    · have h := ih (R+3^k.2) (by
        intro i hi r
        have a := gap d (b+i) (b+n) (by omega) (r.trans e.symm)
        have g : odds (b+i) d=k.2 := congrArg Prod.snd r
        rw [g] at a
        have := p n (by omega) e
        omega)
      have o : odds (b+n) d=k.2 := congrArg Prod.snd e
      have := p n (by omega) e
      rw [if_pos e,if_pos e,charge,o,Nat.pow_two,Nat.mul_add,Nat.mul_one,Nat.add_mul,Nat.one_mul,
        Nat.mul_add,Nat.mul_add,Nat.mul_add,Nat.mul_one,Nat.mul_add,Nat.mul_one]
      rw [Nat.pow_two,Nat.mul_add,Nat.add_mul,Nat.mul_assoc 2 (3^k.2)] at h
      omega
    · rw [if_neg e,if_neg e,Nat.add_zero,Nat.add_zero]
      exact ih R (fun i h => p i (by omega))

theorem pair (d x : Nat) :
    charge (d+1) x + charge (d+1) (x+2^d) = 4*charge d x + 2*2^d := by
  have z := DeepFork.shadow x 1 d
  simp only [Nat.mul_one] at z
  have l : loss (x+2^d) d = loss x d := by
    unfold loss top base
    rw [z.1,z.2,Nat.mul_add,Nat.mul_add,Nat.mul_comm (2^d) (3^_)]
    omega
  have p : 3^odds x d %2=1 := by
    generalize odds x d = j
    induction j with
    | zero => decide
    | succ j ih => rw [Nat.pow_succ];omega
  simp only [charge,odds,exactLoss,z.1,z.2,l,Nat.pow_add]
  rcases (show run x d%2=0 ∨ run x d%2=1 by omega) with e|e
  · rw [e,show (run x d + 3^odds x d)%2=1 by omega];simp;omega
  · rw [e,show (run x d + 3^odds x d)%2=0 by omega];simp;omega

theorem budget (d b : Nat) :
    2*bill (fun i => charge d (b+i)) (2^d) = (d+2)*4^d := by
  induction d with
  | zero => simp [bill,charge,loss,top,base,odds,run]
  | succ d ih =>
    have g (m : Nat) : bill (fun i => charge (d+1) (b+i)+charge (d+1) (b+(i+2^d))) m =
        4*bill (fun i => charge d (b+i)) m + m*(2*2^d) := by
      induction m with
      | zero => simp [bill]
      | succ m r =>
        rw [bill,r,bill,← Nat.add_assoc b m,pair,Nat.succ_mul m,Nat.mul_add]
        omega
    rw [Nat.pow_succ 2,Nat.mul_comm _ 2,SeedMass.parts,g,
      show 2^d*(2*2^d)=2*4^d by rw [Nat.mul_left_comm,← Nat.mul_pow],
      Nat.pow_succ 4,Nat.mul_comm (4^d),← Nat.mul_assoc (d+1+2),Nat.mul_comm _ 4,
      Nat.mul_assoc 4 (d+1+2),show d+1+2=d+2+1 by omega,Nat.succ_mul (d+2)]
    omega

theorem all (d b : Nat) :
    2*total (keys d b (2^d)) (fun k => 3^k.2*(size d b (2^d) k)^2) ≤ (d+2)*4^d := by
  have t (l : List Key) :
      total l (fun k => 3^k.2*(size d b (2^d) k)^2) ≤ total l (mass d b (2^d) (charge d)) := by
    induction l with
    | nil => exact Nat.le_refl _
    | cons k l ih =>
      have v := triangular d b (2^d) k 0 (fun _ _ _ => Nat.zero_le _)
      rw [total,total];omega
  have h := t (keys d b (2^d))
  rw [group] at h
  rw [← budget d b]
  exact Nat.mul_le_mul_left _ h

theorem restricted (d b s : Nat) (P : Key → Prop) (dep : ∀ k, P k → k.2=s) :
    let l := keys d b (2^d)
    2*3^s*(total l (fun k => bit (P k) * size d b (2^d) k))^2 ≤
    total l (fun k => bit (P k)) * ((d+2)*4^d) := by
  intro l
  have e (r : List Key) : 3^s * total r (fun k => bit (P k)*(size d b (2^d) k)^2) ≤
      total r (fun k => 3^k.2*(size d b (2^d) k)^2) := by
    induction r with
    | nil => simp [total]
    | cons k r ih =>
      rw [total,total,Nat.mul_add]
      apply Nat.add_le_add _ ih
      by_cases p : P k
      · simp [bit,p,dep k p]
      · simp [bit,p]
  apply Nat.le_trans (Nat.mul_le_mul_left _ (restrictedSquare l P (size d b (2^d))))
  rw [Nat.mul_left_comm (2*3^s),Nat.mul_assoc 2]
  exact Nat.mul_le_mul_left _ (Nat.le_trans (Nat.mul_le_mul_left _ (e l)) (all d b))
#print axioms gap
#print axioms all
#print axioms restricted
end PackingEnergy
