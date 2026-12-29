import Std

namespace ScaleVariance

def T (x : Nat) := if x % 2 = 0 then x / 2 else (3*x+1)/2
def run : Nat → Nat → Nat
  | 0, x => x
  | k+1, x => run k (T x)

def odds : Nat → Nat → Nat
  | 0, _ => 0
  | k+1, x => odds k (T x) + (if x % 2 = 0 then 0 else 1)

theorem compareThree (k y : Nat)
    (a : run (k+1) (2*y) = run (k+1) (2*y+1))
    (b : run k (3*y+2) = run k (3*y)) :
    run k y = run k (3*y) := by
  have h : T (2*y) = y := by unfold T; split <;> omega
  have g : T (2*y+1) = 3*y+2 := by unfold T; split <;> omega
  rw [run, run, h, g] at a
  exact a.trans b

theorem unit (x : Nat) :
    3^(if x % 2 = 0 then 0 else 1 : Nat)*x ≤ 2*T x ∧
    2*T x ≤ 3^(if x % 2 = 0 then 0 else 1 : Nat)*x + 1 := by
  unfold T
  split <;> simp <;> omega

theorem bounds (k x : Nat) :
    3^(odds k x)*x ≤ 2^k*run k x ∧
    2^k*run k x + 3^(odds k x) ≤ 3^(odds k x)*(x + 2^k) := by
  induction k generalizing x with
  | zero => simp [run, odds]
  | succ k ih =>
    obtain ⟨a,b⟩ := ih (T x)
    obtain ⟨c,d⟩ := unit x
    let u := 3^(odds k (T x))
    let v := (3:Nat)^(if x % 2 = 0 then 0 else 1 : Nat)
    have pos : 1 ≤ v := Nat.pow_pos (by decide)
    have skew : 2*(T x+2^k)+v ≤ v*(x+2^(k+1))+2 := by
      change 2*T x ≤ v*x+1 at d
      have e := Nat.mul_le_mul_right (2^k) pos
      have p : 1 ≤ (2:Nat)^k := Nat.pow_pos (by decide)
      have g := Nat.mul_le_mul_left v p
      rw [Nat.mul_add v, Nat.pow_succ, ← Nat.mul_assoc v]
      by_cases he : x%2 = 0
      · simp [v,he] at d ⊢
        omega
      · simp [v,he] at d ⊢
        omega
    have scale : 3^odds (k+1) x = u*v := by
      rw [odds, Nat.pow_add]
    have eq : 2^(k+1)*run (k+1) x = (2^k*run k (T x))*2 := by
      rw [run, Nat.pow_succ]; ac_rfl
    rw [scale,eq]
    constructor
    · rw [Nat.mul_assoc]
      exact Nat.le_trans (Nat.mul_le_mul_left _ c)
        (by rw [show u*(2*T x) = (u*T x)*2 by ac_rfl]
            exact Nat.mul_le_mul_right 2 a)
    · have m := Nat.mul_le_mul_left u skew
      rw [Nat.mul_add u, Nat.mul_add u (v*_),
          show u*(2*(T x+2^k)) = u*(T x+2^k)*2 by ac_rfl] at m
      rw [Nat.mul_assoc u v]
      change 2^k*run k (T x) + u ≤ u*(T x+2^k) at b
      omega

theorem zone {k q x s : Nat} (hk : 0 < k)
    (lo : 3^s*q ≤ x) (hi : x < 3^s*(q+2)) (big : 2^k ≤ q) :
    3^(s+odds k x)*q ≤ 2^k * run k x ∧
    2^k * run k x < 3^(s+odds k x+1)*q := by
  obtain ⟨a,b⟩ := bounds k x
  have e : 3^(s+odds k x) = 3^odds k x * 3^s := by
    rw [Nat.pow_add,Nat.mul_comm]
  constructor
  · rw [e,Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_left _ lo) a
  · have p : 1 ≤ (3:Nat)^s := Nat.pow_pos (by decide)
    have c := Nat.mul_le_mul_right (2^k) p
    have d := Nat.mul_le_mul_left (3^s) big
    have double : 2 ≤ 2^k := by
      have h : 0 < k := by omega
      cases k with
      | zero => omega
      | succ j =>
        have t : 1 ≤ (2:Nat)^j := Nat.pow_pos (by decide)
        rw [Nat.pow_succ]; omega
    have cap : x+2^k ≤ 3^s*(3*q) := by
      have f := Nat.mul_le_mul_left (3^s) double
      rw [Nat.mul_add] at hi
      rw [show 3^s*(3*q) = 3^s*q*3 by ac_rfl]
      omega
    have g := Nat.mul_le_mul_left (3^odds k x) cap
    have h : 0 < (3:Nat)^odds k x := Nat.pow_pos (by decide)
    rw [Nat.pow_succ, e, Nat.mul_assoc, Nat.mul_assoc]
    omega

theorem separated {k q x y s t : Nat} (hk : 0 < k) (big : 2^k ≤ q)
    (lx : 3^s*q ≤ x) (hx : x < 3^s*(q+2))
    (ly : 3^t*q ≤ y) (hy : y < 3^t*(q+2))
    (same : run k x = run k y) :
    s + odds k x = t + odds k y := by
  obtain ⟨a,b⟩ := zone hk lx hx big
  obtain ⟨c,d⟩ := zone hk ly hy big
  rw [same] at a b
  have up : ∀ i j : Nat, i < j → 3^(i+1)*q ≤ 3^j*q := by
    intro i j lt
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) lt)
  apply Nat.le_antisymm
  · apply Nat.le_of_not_gt
    intro h
    have := up _ _ h
    omega
  · apply Nat.le_of_not_gt
    intro h
    have := up _ _ h
    omega

#print axioms compareThree
#print axioms bounds
#print axioms separated

end ScaleVariance

