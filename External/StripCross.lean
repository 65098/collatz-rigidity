-- Lean 4.30.0-rc2. Short asynchronous collisions inside one middle block.
import StripSlab
namespace StripCross
open IslandRestart OddCharge StripExtensions StripSlab Clock24 CrossScale ChargeLanding
noncomputable section

theorem noSmall {x X a b R B : ℕ} (h : X+R≤x+B)
    (r : a*x≤b*(X+R)) (g : b*B<x) : a≤b := by
  by_contra! l
  have t := (Nat.mul_le_mul_right x (show b+1≤a by omega)).trans
    (r.trans (Nat.mul_le_mul_left b h))
  rw [Nat.succ_mul,Nat.mul_add] at t
  omega

theorem separate {x X a b R B k : ℕ} (h : X+R≤x+B) (H : x+R≤X+B)
    (v : 2^k*B<x) (V : 2^k*B<X)
    (r : 2^k*3^a*x≤3^b*(X+R)) (s : 3^b*X≤2^k*3^a*(x+R)) :
    k=0 ∧ a=b := by
  let j := min a b
  let A := 2^k*3^(a-j)
  let C := 3^(b-j)
  have p : 2^k*3^a=3^j*A := by
    unfold A;rw [mul_left_comm,← pow_add,Nat.add_sub_of_le (min_le_left a b)]
  have q : 3^b=3^j*C := by unfold C;rw [← pow_add,Nat.add_sub_of_le (min_le_right a b)]
  rw [p,q,mul_assoc (3^j) A,mul_assoc (3^j) C] at r s
  have u := Nat.le_of_mul_le_mul_left r (by positivity : 0<3^j)
  have w := Nat.le_of_mul_le_mul_left s (by positivity : 0<3^j)
  have m : A≤2^k ∨ C≤2^k := by
    rcases le_total a b with l|l
    · left;simp [A,j,min_eq_left l]
    right;simp [C,j,min_eq_right l,Nat.one_le_two_pow]
  have e : A=C := by
    rcases lt_trichotomy A C with l|l|l
    · have z : A≤2^k := by omega
      exact False.elim (l.not_ge (noSmall H w ((Nat.mul_le_mul_right _ z).trans_lt V)))
    · exact l
    have z : C≤2^k := by omega
    exact False.elim (l.not_ge (noSmall h u ((Nat.mul_le_mul_right _ z).trans_lt v)))
  have y : 2^k*3^a=3^b := by rw [p,q,e]
  have z : k=0 := by
    by_contra! l
    have d := dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 (show 1≤k by omega)) (3^a)
    rw [pow_one,y] at d
    have := Nat.mod_eq_zero_of_dvd d
    rw [Nat.pow_mod] at this
    simp at this
  rw [z,pow_zero,one_mul] at y
  exact ⟨z,Nat.pow_right_injective (by decide : 1<3) y⟩

theorem protect {D x i L m : ℕ} (p : 0< i) (l : ∀ j< i, ¬Hit D x j) (t : m≤ i+L) :
    ∀ j<m, ¬Hit (D+L+1) x j := by
  intro j e g
  by_cases w : j< i
  · exact l j w ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0<2)
      (show D≤D+L+1 by omega))).trans g)
  have h : i-1≤j := by omega
  have a := splitOdds x (i-1) (j-(i-1))
  rw [Nat.add_sub_of_le h] at a
  have o : odds x (i-1)≤odds x j := by omega
  apply l (i-1) (by omega)
  apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos (L+1))
  rw [mul_assoc,← pow_add,← pow_add,← add_assoc D]
  exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<3) o)).trans
    (g.trans (Nat.pow_le_pow_right (by decide) (by omega)))

theorem collision {x X D i L m n R B : ℕ} (p : 0< i) (a : ∀ j< i, ¬Hit D x j)
    (b : ∀ j< i, ¬Hit D X j) (l : m≤n) (v : n≤ i+L) (u : n≤m+L)
    (w : (i+L)*2^(D+L+1)≤R)
    (h : X+R≤x+B) (H : x+R≤X+B) (f : 2^L*B<x) (F : 2^L*B<X)
    (e : run x m=run X n) :
    m=n ∧ odds x m=odds X n ∧ X≤x+R ∧ x≤X+R := by
  let k := n-m
  have c : 2^k*B≤2^L*B := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by unfold k;omega))
  have t : top X n=2^k*top x m := by
    unfold top;rw [e,← mul_assoc,← pow_add,show k+m=n by unfold k;omega]
  have bound {z j : ℕ} (g : ∀ u< i, ¬Hit D z u) (q : j≤ i+L) :
      top z j≤3^odds z j*(z+R) :=
    (box (protect p g q)).trans (Nat.mul_le_mul_left _
      (Nat.add_le_add_left ((Nat.mul_le_mul_right _ q).trans w) _))
  have r := ((Nat.mul_le_mul_left (2^k) (ordered x m)).trans_eq t.symm).trans (bound b v)
  have s := ((ordered X n).trans_eq t).trans (Nat.mul_le_mul_left _ (bound a (l.trans v)))
  unfold base at r s
  rw [← mul_assoc] at r s
  obtain ⟨z,o⟩ := separate h H (c.trans_lt f) (c.trans_lt F) r s
  rw [z,pow_zero,one_mul,o] at r s
  exact ⟨by unfold k at z;omega,o,Nat.le_of_mul_le_mul_left s (by positivity),
    Nat.le_of_mul_le_mul_left r (by positivity)⟩
#print axioms separate
#print axioms protect
#print axioms collision
end
end StripCross
