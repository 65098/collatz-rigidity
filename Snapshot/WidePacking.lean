import PortalMass
import FoldShell
namespace WidePacking
open CrossScale Clock24 WordCover WordClasses OddCharge PackingEnergy
open Classical
theorem longBudget (d b q : Nat) :
    2*bill (fun i => charge d (b+i)) (q*2^d) = q*((d+2)*4^d) := by
  induction q with
  | zero => simp [bill]
  | succ q ih =>
    have h := FoldShell.join (charge d) b (q*2^d) (2^d)
    unfold FoldShell.sum at h
    rw [Nat.succ_mul q,h,Nat.mul_add,ih,budget,Nat.succ_mul q]
theorem many (d b q : Nat) :
    2*total (keys d b (q*2^d)) (fun k => 3^k.2*(size d b (q*2^d) k)^2) ≤ q*((d+2)*4^d) := by
  have t (l : List Key) :
      total l (fun k => 3^k.2*(size d b (q*2^d) k)^2) ≤ total l (mass d b (q*2^d) (charge d)) := by
    induction l with
    | nil => exact Nat.le_refl _
    | cons k l ih =>
      have v := triangular d b (q*2^d) k 0 (fun _ _ _ => Nat.zero_le _)
      rw [total,total];omega
  have h := t (keys d b (q*2^d))
  rw [group] at h
  rw [← longBudget d b q]
  exact Nat.mul_le_mul_left _ h

theorem part (d b s q : Nat) (P : Key → Prop) (dep : ∀ k, P k → k.2=s) :
    let l := keys d b (q*2^d)
    2*3^s*(total l (fun k => bit (P k) * size d b (q*2^d) k))^2 ≤
    total l (fun k => bit (P k)) * (q*((d+2)*4^d)) := by
  intro l
  have e (r : List Key) : 3^s * total r (fun k => bit (P k)*(size d b (q*2^d) k)^2) ≤
      total r (fun k => 3^k.2*(size d b (q*2^d) k)^2) := by
    induction r with
    | nil => simp [total]
    | cons k r ih =>
      rw [total,total,Nat.mul_add]
      apply Nat.add_le_add _ ih
      by_cases p : P k
      · simp [bit,p,dep k p]
      · simp [bit,p]
  apply Nat.le_trans (Nat.mul_le_mul_left _ (restrictedSquare l P (size d b (q*2^d))))
  rw [Nat.mul_left_comm (2*3^s),Nat.mul_assoc 2]
  exact Nat.mul_le_mul_left _ (Nat.le_trans (Nat.mul_le_mul_left _ (e l)) (many d b q))
theorem pull (d b s Y q : Nat) (P : Nat → Prop) :
    2*3^s*(bill (fun i => bit (odds (b+i) d=s ∧ run (b+i) d<Y ∧ P (run (b+i) d))) (q*2^d))^2 ≤
      bill (fun z => bit (P z)) Y * (q*((d+2)*4^d)) := by
  let Q := fun k : Key => k.2=s ∧ k.1<Y ∧ P k.1
  have a := part d b s q Q (fun _ h => h.1)
  have u := weighted d b (q*2^d) (fun _ => 1) (fun k => bit (Q k))
  simp only [Nat.mul_one] at u
  change 2*3^s*(bill (fun i => bit (Q (key d (b+i)))) (q*2^d))^2 ≤ _
  rw [← u]
  exact Nat.le_trans a (Nat.mul_le_mul_right _ (PortalMass.support _ (distinct d b (q*2^d)) s Y P))


#print axioms pull
end WidePacking
