import DeepFork
namespace TripleAverage
open OddCharge HubVariance

theorem add (f g : Nat → Nat) (n : Nat) :
    bill (fun a => f a + g a) n = bill f n + bill g n := by
  induction n with
  | zero => simp [bill]
  | succ n ih => rw [bill,ih,bill,bill];omega

theorem scale (c : Nat) (f : Nat → Nat) (n : Nat) :
    bill (fun a => c*f a) n = c*bill f n := by
  induction n with
  | zero => simp [bill]
  | succ n ih => rw [bill,ih,bill,Nat.mul_add]

theorem swap (f : Nat → Nat → Nat) (n m : Nat) :
    bill (fun a => bill (f a) m) n = bill (fun b => bill (fun a => f a b) n) m := by
  induction n with
  | zero =>
    simp only [bill]
    induction m with
    | zero => rfl
    | succ m ih => rw [bill,← ih]
  | succ n ih => rw [bill,ih];simp only [bill,add]

theorem peak (f : Nat → Nat) (n : Nat) (pn : 0<n) :
    ∃ a, a<n ∧ bill f n ≤ n*f a := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : 0<n
    · obtain ⟨a,b,c⟩ := ih h
      rw [bill]
      by_cases g : f a≤f n
      · have := Nat.mul_le_mul_left n g
        exact ⟨n,by omega,by rw [Nat.succ_mul];omega⟩
      · exact ⟨a,by omega,by rw [Nat.succ_mul];omega⟩
    · subst_vars
      rw [show n=0 by omega]
      exact ⟨0,by omega,by simp [bill]⟩

def score (A : Nat → Nat) (B C : Nat → Nat → Nat) (n q d : Nat) :=
  bill (fun a => A a * (B a q * C a d)) n

theorem total (A : Nat → Nat) (B C : Nat → Nat → Nat) (n m : Nat) :
    bill (fun q => bill (score A B C n q) n) m =
    bill (fun a => A a * (bill (B a) m * bill (C a) n)) n := by
  unfold score
  have e (q : Nat) : bill (fun d => bill (fun a => A a*(B a q*C a d)) n) n =
      bill (fun a => A a*(B a q*bill (C a) n)) n := by
    rw [swap]
    simp only [scale]
  simp only [e]
  rw [swap]
  simp only [scale]
  have g (a : Nat) : bill (fun q => B a q*bill (C a) n) m = bill (B a) m*bill (C a) n := by
    simp only [Nat.mul_comm _ (bill (C a) n),scale]
  simp only [g]

theorem select (A : Nat → Nat) (B C : Nat → Nat → Nat) (n m : Nat)
    (pn : 0<n) (pm : 0<m) :
    ∃ q<m, ∃ d<n, bill (fun a => A a * (bill (B a) m * bill (C a) n)) n ≤
      m*(n*score A B C n q d) := by
  obtain ⟨q,hq,g⟩ := peak (fun q => bill (score A B C n q) n) m pm
  obtain ⟨d,hd,w⟩ := peak (score A B C n q) n pn
  rw [total] at g
  exact ⟨q,hq,d,hd,Nat.le_trans g (Nat.mul_le_mul_left _ w)⟩

theorem mass (A : Nat → Nat) (B C : Nat → Nat → Nat) (n m P Q R : Nat)
    (pn : 0<n) (pm : 0<m) (x : n≤P*bill A n)
    (y : ∀ a<n, m≤Q*bill (B a) m) (z : ∀ a<n, n≤R*bill (C a) n) :
    ∃ q<m, ∃ d<n, n ≤ (P*Q*R)*score A B C n q d := by
  obtain ⟨q,hq,d,hd,g⟩ := select A B C n m pn pm
  refine ⟨q,hq,d,hd,?_⟩
  have h := mono (fun a => (m*n)*A a) (fun a => (Q*R)*(A a*(bill (B a) m*bill (C a) n))) n (by
    intro a ha
    have e := Nat.mul_le_mul_right (A a) (Nat.mul_le_mul (y a ha) (z a ha))
    apply Nat.le_trans e
    exact Nat.le_of_eq (by ac_rfl))
  rw [scale,scale] at h
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos pm pn)
  calc
    _ ≤ _ := Nat.mul_le_mul_left (m*n) x
    _ = P*((m*n)*bill A n) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left P h
    _ ≤ _ := Nat.mul_le_mul_left P (Nat.mul_le_mul_left (Q*R) g)
    _ = _ := by ac_rfl
#print axioms total
#print axioms mass
end TripleAverage
