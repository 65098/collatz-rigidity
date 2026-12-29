import Proofs.DepthBarrier
namespace CentralSupport
open CoverProgress WordClasses CrossScale Clock24 FoldShell OddCharge WordCover
open Classical

def delta (d s : Nat) := (2*s-d)+(d-2*s)
def cost (d s : Nat) := delta d s * delta d s

theorem splitCost (d s : Nat) :
    cost (d+1) s + cost (d+1) (s+1) = 2*cost d s + 2 := by
  unfold cost
  by_cases h : 2*s=d
  · rw [show delta d s=0 by unfold delta;omega,show delta (d+1) s=1 by unfold delta;omega,show delta (d+1) (s+1)=1 by unfold delta;omega]
  have q (n : Nat) : n*n+(n+2)*(n+2)=2*((n+1)*(n+1))+2 := by
    simp only [Nat.mul_add,Nat.add_mul];omega
  by_cases t : 2*s<d
  · let n := d-2*s-1
    rw [show delta d s=n+1 by unfold delta n;omega,
        show delta (d+1) s=n+2 by unfold delta n;omega,
        show delta (d+1) (s+1)=n by unfold delta n;omega,Nat.add_comm]
    exact q n
  · let n := 2*s-d-1
    rw [show delta d s=n+1 by unfold delta n;omega,
        show delta (d+1) s=n by unfold delta n;omega,
        show delta (d+1) (s+1)=n+2 by unfold delta n;omega]
    exact q n

theorem pair (d x : Nat) :
    cost (d+1) (odds x (d+1)) + cost (d+1) (odds (x+2^d) (d+1)) =
    2*cost d (odds x d)+2 := by
  have z := DeepFork.shadow x 1 d
  simp only [Nat.mul_one] at z
  have p : 3^odds x d%2=1 := by
    generalize odds x d = j
    induction j with
    | zero => decide
    | succ j ih => rw [Nat.pow_succ];omega
  rw [odds,odds,z.1,z.2]
  by_cases h : run x d%2=0
  · rw [h,show (run x d+3^odds x d)%2=1 by omega];exact splitCost d _
  · rw [show run x d%2=1 by omega,show (run x d+3^odds x d)%2=0 by omega,Nat.add_comm]
    exact splitCost d _

theorem variance (d b : Nat) :
    bill (fun i => cost d (odds (b+i) d)) (2^d) = d*2^d := by
  induction d with
  | zero => simp [bill,cost,delta,odds]
  | succ d ih =>
    rw [Nat.pow_succ,Nat.mul_comm (2^d) 2,SeedMass.parts]
    have q (m : Nat) :
        bill (fun i => cost (d+1) (odds (b+i) (d+1)) + cost (d+1) (odds (b+(i+2^d)) (d+1))) m =
        2*bill (fun i => cost d (odds (b+i) d)) m + 2*m := by
      induction m with
      | zero => simp [bill]
      | succ m h =>
        rw [bill,bill,← Nat.add_assoc b m,pair,h];omega
    rw [q,ih,Nat.succ_mul d,Nat.mul_left_comm d 2]

def count (d b : Nat) (paid : Key → Nat) :=
  bill (fun i => paid (key d (b+i))) (2^d)
def weight (d b : Nat) (paid : Key → Nat) :=
  total (keys d b (2^d)) (fun k => paid k * 3^(d-k.2))

theorem trimmed (d b R : Nat) (paid : Key → Nat) (bound : ∀ k, paid k ≤ 1) :
    3^d * count d b paid ≤
    3^d * exceptions d b R + weight d b paid * R := by
  let good := fun x => bit (price d x ≤ R)
  have q (l : List Key) (h : ∀ k ∈ l, k.2≤d) :
      3^d * total l (fun k => paid k * mass d b (2^d) good k) ≤
      total l (fun k => paid k * 3^(d-k.2)) * R := by
    induction l with
    | nil => simp [total]
    | cons k l ih =>
      rw [total,total,Nat.mul_add,Nat.add_mul]
      apply Nat.add_le_add _ (ih (fun j p => h j (by simp [p])))
      have u : 3^k.2 * mass d b (2^d) good k ≤ R :=
        trimmedClass d b (2^d) R k 0 (by omega) (fun _ _ _ => Nat.zero_le _)
      rw [show 3^d=3^(d-k.2)*3^k.2 by rw [← Nat.pow_add,Nat.sub_add_cancel (h k (by simp))]]
      exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.mul_le_mul_left (paid k * 3^(d-k.2)) u)
  have u := q (keys d b (2^d)) (fun _ p => depth p)
  rw [weighted d b (2^d) good paid] at u
  apply Nat.le_trans _ (Nat.add_le_add_left u _)
  rw [← Nat.mul_add]
  apply Nat.mul_le_mul_left
  unfold exceptions
  rw [← TripleAverage.add]
  apply HubVariance.mono
  intro i _
  have c : paid (key d (b+i)) ≤ 1 := bound _
  change paid (key d (b+i)) ≤ _
  by_cases t : price d (b+i) ≤ R
  · simp [good,bit,t,Nat.not_lt_of_ge t]
  · simpa [good,bit,t,Nat.lt_of_not_ge t] using c

theorem uniform (d b A : Nat) (paid : Key → Nat) (bound : ∀ k, paid k ≤ 1) :
    A * 3^d * count d b paid ≤
    (50*3^d + A^3 * weight d b paid) * 2^d := by
  have h := Nat.mul_le_mul_left A (trimmed d b (2^d*(A*A)) paid bound)
  rw [Nat.mul_add] at h
  rw [Nat.mul_assoc,Nat.add_mul]
  apply Nat.le_trans h
  apply Nat.add_le_add
  · rw [Nat.mul_left_comm A (3^d),Nat.mul_comm 50,Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (exceptionalTail d b A)
  · exact Nat.le_of_eq (by rw [Nat.pow_succ,Nat.pow_two];ac_rfl)

noncomputable def center (c d : Nat) (k : Key) :=
  if cost d k.2 ≤ 2*c*d then live k.1 else 0

theorem centerBound (c d : Nat) (k : Key) : center c d k ≤ 1 := by
  unfold center live
  split
  · split <;> omega
  · omega

theorem concentration (c d b : Nat) (p : 0<d)
    (h : 2^d ≤ c * sum live b (2^d)) :
    2^d ≤ 2*c * count d b (center c d) := by
  have q (m : Nat) :
      2*c*d * sum live b m ≤
      2*c*d * bill (fun i => center c d (key d (b+i))) m +
      bill (fun i => cost d (odds (b+i) d)) m := by
    unfold sum
    induction m with
    | zero => simp [bill]
    | succ m ih =>
      rw [bill,bill,bill,Nat.mul_add,Nat.mul_add]
      have t : 2*c*d * live (b+m) ≤
          2*c*d * center c d (key d (b+m)) + cost d (odds (b+m) d) := by
        have e : live (b+m)=live (run (b+m) d) := by
          unfold live; rw [WordCover.reach (b+m) d]
        rw [e]
        simp only [center,key]
        split
        · omega
        · unfold live;split <;> simp <;> omega
      omega
  have u := q (2^d)
  rw [variance,Nat.mul_comm (2*c) d,Nat.mul_assoc d,Nat.mul_assoc d (2*c)] at u
  have r := Nat.mul_le_mul_left d (Nat.mul_le_mul_left 2 h)
  rw [← Nat.mul_assoc 2 c,Nat.mul_left_comm d 2] at r
  apply Nat.le_of_mul_le_mul_left _ p
  unfold count
  omega

theorem necessary (c d b : Nat) (p : 0<d)
    (h : 2^d ≤ c * sum live b (2^d)) :
    3^d ≤ (51*(2*c))^3 * weight d b (center c d) := by
  have u := uniform d b (51*(2*c)) _ (centerBound c d)
  have r := Nat.mul_le_mul_left (51*3^d) (concentration c d b p h)
  rw [← Nat.mul_assoc,Nat.mul_right_comm 51 (3^d) (2*c)] at r
  have t := Nat.le_of_mul_le_mul_right (Nat.le_trans r u)
    (Nat.pow_pos (by decide : 0<2))
  omega


/-- Height-limited version allows a finite safety test at each endpoint. -/
noncomputable def window (c d H : Nat) :=
  weight d (2^d) (fun k => if cost d k.2 ≤ 2*c*d then miss H k.1 else 0)

theorem compareWindow (c d H : Nat) :
    weight d (2^d) (center c d) ≤ window c d H := by
  unfold window weight
  generalize keys d (2^d) (2^d) = l
  induction l with
  | nil => exact Nat.le_refl _
  | cons k l ih =>
    rw [total,total]
    apply Nat.add_le_add _ ih
    apply Nat.mul_le_mul_right
    simp only [center]
    split
    · exact FoldShell.dom _ _
    · exact Nat.le_refl _

end CentralSupport
