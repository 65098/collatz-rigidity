import CoverBudget
namespace SeedMass
open CrossScale Clock24 WordCover OddCharge CoverBudget
open Classical
noncomputable def fee (n y : Nat) := if Early n y then 3*3^odds y n else 2*2^n

theorem cap (n y : Nat) (e : Early n y) : fee (n+1) y ≤ 3*3^odds y (n+1) := by
  by_cases h : Early (n+1) y
  · simp [fee,h]
  rw [fee,if_neg h]
  apply Nat.le_of_not_lt
  intro f
  apply h
  intro i p q
  by_cases t : i≤n
  · exact e i p t
  rw [show i=n+1 by omega];omega

theorem prior (n y : Nat) : Early n (y+2^n) ↔ Early n y := by
  have e (i : Nat) (q : i≤n) : odds (y+2^n) i = odds y i := by
    have t := (DeepFork.shadow y (2^(n-i)) i).1
    rw [← Nat.pow_add,Nat.add_sub_of_le q] at t
    exact t
  constructor
  · intro h i p q
    rw [← e i q];exact h i p q
  · intro h i p q
    rw [e i q];exact h i p q

theorem pair (n y : Nat) : fee (n+1) y + fee (n+1) (y+2^n) ≤ 4*fee n y := by
  by_cases e : Early n y
  · have a := cap n y e
    have b := cap n (y+2^n) ((prior n y).mpr e)
    have z := DeepFork.shadow y 1 n
    simp only [Nat.mul_one] at z
    rw [odds,Nat.pow_add] at a
    rw [odds,z.1,z.2,Nat.pow_add] at b
    rw [show fee n y=3*3^odds y n by simp [fee,e]]
    have o : 3^odds y n % 2 = 1 := by
      generalize odds y n = s
      induction s with
      | zero => decide
      | succ s ih => rw [Nat.pow_succ];omega
    rcases (show run y n % 2=0 ∨ run y n % 2=1 by omega) with h|h
    · rw [h,Nat.pow_zero] at a
      rw [show (run y n + 3^odds y n)%2=1 by omega,Nat.pow_one] at b
      omega
    · rw [h,Nat.pow_one] at a
      rw [show (run y n + 3^odds y n)%2=0 by omega,Nat.pow_zero] at b
      omega
  · have g (x : Nat) (u : ¬ Early n x) : ¬ Early (n+1) x :=
      fun h => u (fun i a b => h i a (by omega))
    simp only [fee,if_neg e,if_neg (g y e),if_neg (g _ (mt (prior n y).mp e)),Nat.pow_succ]
    omega

theorem parts (f : Nat → Nat) (m : Nat) :
    bill f (2*m) = bill (fun i => f i + f (i+m)) m := by
  rw [TripleAverage.add,Nat.two_mul]
  have e (k : Nat) : bill f (m+k) = bill f m + bill (fun i => f (i+m)) k := by
    induction k with
    | zero => simp [bill]
    | succ k ih => rw [← Nat.add_assoc,bill,ih,bill,Nat.add_assoc,Nat.add_comm k m]
  exact e m

theorem start (y : Nat) : fee 1 y = if y%2=0 then 3 else 4 := by
  have t : Early 1 y ↔ y%2=0 := by
    constructor
    · intro e
      have h := e 1 (by decide) (by decide)
      simp [odds,run] at h
      by_cases g : y%2=1
      · rw [g] at h;omega
      omega
    · intro e i p q
      rw [show i=1 by omega];simp [odds,run,e]
  by_cases h : y%2=0 <;> simp [fee,t,h,odds,run]

theorem budget (n b : Nat) (p : 0<n) :
    4*bill (fun j => fee n (b+j)) (2^n) ≤ 7*2^n*2^n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : n=0
    · subst n
      simp [bill,start]
      split <;> split <;> omega
    have v := ih (by omega)
    have q : bill (fun j => fee (n+1) (b+j)) (2^(n+1)) ≤
        4*bill (fun j => fee n (b+j)) (2^n) := by
      rw [Nat.pow_succ,Nat.mul_comm _ 2,parts,← TripleAverage.scale]
      apply HubVariance.mono
      intro i _
      rw [← Nat.add_assoc]
      exact pair n (b+i)
    rw [Nat.pow_succ,show 7*(2^n*2)*(2^n*2)=4*(7*2^n*2^n) by
      rw [show 4=2*2 by decide];ac_rfl]
    rw [Nat.pow_succ] at q
    omega

theorem seeds (n b : Nat) (p : 0<n) :
    2^n ≤ 8*bill (fun j => bit (Early n (b+j))) (2^n) := by
  have v := budget n b p
  have t (m : Nat) : m*(2*2^n) ≤ bill (fun j => fee n (b+j)) m +
      (2*2^n)*bill (fun j => bit (Early n (b+j))) m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.succ_mul,bill,bill,Nat.mul_add]
      by_cases h : Early n (b+m) <;> simp only [fee,bit,h,↓reduceIte,Nat.mul_one,Nat.mul_zero] at * <;> omega
  have a := t (2^n)
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by decide : 0<2) : 0<2^n)
  rw [Nat.mul_left_comm (2^n) 8]
  rw [Nat.mul_left_comm, Nat.mul_assoc] at a
  rw [Nat.mul_assoc] at v
  omega
#print axioms seeds
end SeedMass
