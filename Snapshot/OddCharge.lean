import JointReturn

namespace OddCharge
open CrossScale Clock24
def top (x i : Nat) := 2^i * run x i
def base (x i : Nat) := 3^(odds x i)*x
def loss (x i : Nat) := top x i - base x i

theorem update (x i : Nat) :
    (run x i % 2 = 0 ∧ top x (i+1) = top x i ∧ base x (i+1) = base x i) ∨
    (run x i % 2 = 1 ∧ top x (i+1) = 3*top x i+2^i ∧
      base x (i+1) = 3*base x i) := by
  by_cases h : run x i % 2 = 0
  · left
    refine ⟨h,?_,?_⟩
    · unfold top
      rw [run,Nat.pow_succ,Nat.mul_assoc,show 2*T (run x i) = run x i by unfold T;split <;> omega]
    · simp [base,odds,h]
  · have o : run x i % 2 = 1 := by omega
    right
    refine ⟨o,?_,?_⟩
    · unfold top
      rw [run,Nat.pow_succ,Nat.mul_assoc,
        show 2*T (run x i) = 3*run x i+1 by unfold T;split <;> omega,
        Nat.mul_add,Nat.mul_one,Nat.mul_left_comm]
    · unfold base
      rw [odds,o,Nat.pow_succ,Nat.mul_comm (3^_),Nat.mul_assoc]

theorem ordered (x i : Nat) : base x i ≤ top x i := by
  induction i with
  | zero => simp [top,base,run,odds]
  | succ i ih => have hp : 0 < 2^i := Nat.pow_pos (by decide); rcases update x i with h|h <;> omega

theorem exactLoss (x i : Nat) :
    loss x (i+1) = if run x i%2 = 0 then loss x i else 3*loss x i+2^i := by
  have eq := ordered x i
  unfold loss
  have hp : 0 < 2^i := Nat.pow_pos (by decide)
  split <;> rcases update x i with h|h <;> omega

theorem forced (x i n v : Nat) (lt : i < n) (hit : run x i = v) (o : v%2=1) :
    top x n ≤ (3*v+1)*loss x n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [exactLoss]
    rcases update x n with ⟨h,a,_⟩|⟨h,a,_⟩
    · have ne : i ≠ n := by intro e; subst i; omega
      have t := ih (by omega)
      rw [if_pos h,a];exact t
    · rw [if_neg (by omega),a,Nat.mul_add,Nat.mul_left_comm (3*v+1) 3]
      have z : 2^n ≤ (3*v+1)*2^n := Nat.le_mul_of_pos_left _ (by omega)
      by_cases t : i=n
      · subst i
        have p : 3*top x n+2^n=(3*v+1)*2^n := by
          unfold top; rw [hit,Nat.add_mul,Nat.one_mul,Nat.mul_comm (2^n),Nat.mul_assoc]
        omega
      · have g := ih (by omega);omega

-- The available per-step budget b(i) is measured in units of 1/R.
def bill (b : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => bill b i + b i

theorem upper (x n R : Nat) (b : Nat → Nat)
    (pay : ∀ i < n, run x i%2=1 → R ≤ b i*(3*run x i+1)) :
    R*loss x n ≤ bill b n * top x n := by
  induction n with
  | zero => simp [loss,top,base,run,odds]
  | succ n ih =>
    have a := ih fun i l => pay i (by omega)
    rw [bill,exactLoss,Nat.add_mul]
    rcases update x n with ⟨h,e,_⟩|⟨h,e,_⟩
    · rw [if_pos h,e];omega
    · have t := Nat.mul_le_mul_right (2^n) (pay n (by omega) h)
      have p : (3*run x n+1)*2^n=top x (n+1) := by
        rw [e];unfold top; rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm (2^n),Nat.mul_assoc]
      rw [Nat.mul_assoc,p] at t
      have g := Nat.mul_le_mul_left (bill b n) (show 3*top x n ≤ top x (n+1) by rw [e]; exact Nat.le_add_right _ _)
      rw [Nat.mul_left_comm] at g
      rw [if_neg (by omega),Nat.mul_add,Nat.mul_left_comm R 3]
      omega

def a (u : Nat) := 49152*u+8977
def b (u : Nat) := 32768*u+5985

theorem quadruple (u : Nat) :
    (run (a u) 14 = 2187*u+400 ∧ odds (a u) 14 = 6) ∧
    (run (3*a u) 14 = 6561*u+1199 ∧ odds (3*a u) 14 = 6) ∧
    (run (b u) 15 = 6561*u+1199 ∧ odds (b u) 15 = 8) ∧
    (run (3*b u) 15 = 2187*u+400 ∧ odds (3*b u) 15 = 6) := by
  unfold a b
  rw [show 3*(49152*u+8977)=147456*u+26931 by omega,
      show 3*(32768*u+5985)=98304*u+17955 by omega]
  exact ⟨JointReturn.spec 14 49152 8977 2187 400 6 u (by decide) (by decide),
    JointReturn.spec 14 147456 26931 6561 1199 6 u (by decide) (by decide),
    JointReturn.spec 15 32768 5985 6561 1199 8 u (by decide) (by decide),
    JointReturn.spec 15 98304 17955 2187 400 6 u (by decide) (by decide)⟩

theorem signedCancel (u : Nat) :
    top (a u) 14 * base (3*a u) 14 * top (b u) 15 * base (3*b u) 15 =
    base (a u) 14 * top (3*a u) 14 * base (b u) 15 * top (3*b u) 15 := by
  obtain ⟨⟨h,i⟩,⟨j,k⟩,⟨l,m⟩,r,s⟩ := quadruple u
  unfold top base
  rw [h,i,j,k,l,m,r,s,show 3^8=3^6*3*3 by decide]
  ac_rfl

theorem sharedRatio (u : Nat) :
    (2*a u)*top (a u) 14 * base (3*b u) 15 =
      (2*a u+1)*base (a u) 14 * top (3*b u) 15 ∧
    (2*a u)*top (3*a u) 14 * base (b u) 15 =
      (2*a u+1)*base (3*a u) 14 * top (b u) 15 := by
  obtain ⟨⟨h,i⟩,⟨j,k⟩,⟨l,m⟩,r,s⟩ := quadruple u
  unfold top base
  rw [h,i,j,k,l,m,r,s,show 3^8=3^6*3*3 by decide, show 2^15=2^14*2 by decide,
      show 2*a u+1=3*b u by unfold a b; omega]
  constructor <;> ac_rfl

theorem cost5 (x y i j r : Nat) (hx : run x r = 5) (hy : ∀ t, run y t ≠ 5)
    (meet : run x i = run y j) : top x i ≤ 16*loss x i :=
  forced x r i 5 (Clock24.hit_orders hx hy meet).1 hx (by decide)
#print axioms exactLoss
#print axioms forced
#print axioms upper
#print axioms signedCancel
#print axioms sharedRatio
#print axioms cost5
end OddCharge
