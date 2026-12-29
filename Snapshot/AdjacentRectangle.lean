-- Lean 4.19 / 4.30.0-rc2. An arbitrary clock gap on adjacent inputs.
import AdjacentLagBudget
namespace AdjacentRectangle
open CrossScale Clock24
theorem box (x d b E : Nat) (l : b≤x) (u : x≤b+1) (c : 2^d≤2^odds x d*E) :
    3^odds x d*b≤2^d*run x d ∧ 2^d*run x d≤3^odds x d*(b+(E+1)) := by
  obtain ⟨a,t,v⟩ := RealWindow.offset x d
  have w := Nat.mul_le_mul_left (3^odds x d) c
  rw [Nat.mul_left_comm (3^_) (2^_)] at w
  have y := Nat.le_of_mul_le_mul_left (Nat.le_trans v w) (Nat.two_pow_pos _)
  have f := Nat.mul_le_mul_left (3^odds x d) (show x+E≤b+(E+1) by omega)
  rw [Nat.mul_add] at f
  have r := Nat.mul_le_mul_left (3^odds x d) l
  constructor
  · exact Nat.le_trans r (by rw [t];omega)
  · rw [t];exact Nat.le_trans (Nat.add_le_add_left (Nat.le_trans (Nat.le_add_right _ _) y) _) f

theorem rational {K b U W : Nat} (big : K*W<b)
    (f : U*b≤K*(b+W)) (g : K*b≤U*(b+W)) : U=K := by
  rw [Nat.mul_add] at f g
  rcases Nat.lt_trichotomy U K with h|h|h
  · have t := Nat.mul_le_mul_right b h
    rw [Nat.succ_mul] at t
    have := Nat.mul_le_mul_right W (Nat.le_of_lt h)
    omega
  · exact h
  · have t := Nat.mul_le_mul_right b h
    rw [Nat.succ_mul] at t
    omega

theorem powers {s t p b W : Nat} (big : 2^p*W<b)
    (f : 3^s*b≤2^p*(3^t*(b+W))) (g : 2^p*(3^t*b)≤3^s*(b+W)) :
    p=0 ∧ s=t := by
  have pos := Nat.two_pow_pos p
  have lw : W<b := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left _ pos) big
  have l : t≤s := by
    apply Nat.le_of_not_gt
    intro a
    have v := Nat.mul_le_mul_right b (Nat.pow_le_pow_right (by decide : 0<3) a)
    rw [Nat.pow_succ',Nat.mul_assoc] at v
    have q := Nat.le_mul_of_pos_left (3^t*b) pos
    have r := Nat.mul_lt_mul_of_pos_left lw (Nat.pow_pos (by decide : 0<3) (n:=s))
    rw [Nat.mul_add] at g;omega
  have e : 3^s=3^t*3^(s-t) := by rw [← Nat.pow_add,Nat.add_sub_of_le l]
  rw [e,Nat.mul_assoc,Nat.mul_left_comm (2^p)] at f g
  have z := rational big (Nat.le_of_mul_le_mul_left f (Nat.pow_pos (by decide)))
    (Nat.le_of_mul_le_mul_left g (Nat.pow_pos (by decide)))
  have o (k : Nat) : 3^k%2=1 := by
    induction k with
    | zero => decide
    | succ k ih => rw [Nat.pow_succ];omega
  have u : p=0 := by
    cases p with
    | zero => rfl
    | succ p => rw [Nat.pow_succ] at z;have := o (s-t);omega
  rw [u,Nat.pow_zero] at z
  refine ⟨u,Nat.le_antisymm ?_ l⟩
  apply Nat.le_of_not_gt
  intro m
  have := Nat.pow_le_pow_right (by decide : 0<3) (show 1≤s-t by omega)
  omega

-- The longer time is j+p. The two initial points can have either order.
theorem rigid {x y b j p E : Nat} (a : b≤x) (c : x≤b+1) (e : b≤y) (f : y≤b+1)
    (u : 2^(j+p)≤2^odds x (j+p)*E) (v : 2^j≤2^odds y j*E)
    (h : 2^p*(E+1)<b) (g : run x (j+p)=run y j) :
    p=0 ∧ odds x (j+p)=odds y j := by
  obtain ⟨l,r⟩ := box _ _ _ _ a c u
  obtain ⟨q,t⟩ := box _ _ _ _ e f v
  have z : 2^(j+p)*run x (j+p)=2^p*(2^j*run y j) := by
    rw [g,Nat.add_comm j p,Nat.pow_add,Nat.mul_assoc]
  rw [z] at l r
  exact powers h (Nat.le_trans l (Nat.mul_le_mul_left _ t)) (Nat.le_trans (Nat.mul_le_mul_left _ q) r)

-- With these integer budgets no asynchronous meeting can be hidden in the rectangle.
theorem forbidden {x y b j p E m r : Nat} (a : b≤x) (c : x≤b+1) (e : b≤y) (f : y≤b+1)
    (u : 2^(j+p)≤2^odds x (j+p)*E) (v : 2^j≤2^odds y j*E)
    (h : 2^p*(E+1)<b) (l : m≤j+p) (w : j+p≤m+r)
    (q : odds x m+r<odds y m ∨ odds y m+r<odds x m) : run x (j+p)≠run y j := by
  intro g
  obtain ⟨z,t⟩ := rigid a c e f u v h g
  subst p
  simp only [Nat.add_zero] at t l w
  have bound (k : Nat) : odds k m≤odds k j ∧ odds k j≤odds k m+r := by
    have s := ChargeLanding.splitOdds k m (j-m)
    rw [Nat.add_sub_of_le (by omega)] at s
    have := Competition.oddsBound (run k m) (j-m)
    omega
  have := bound x
  have := bound y
  omega
#print axioms powers
#print axioms rigid
#print axioms forbidden
end AdjacentRectangle
