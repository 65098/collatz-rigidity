-- Lean 4.19 / 4.30.0-rc2. No mixing assumption is used for deleting the prefix.
import InverseExit
import AdjacentRectangle
namespace InversePrefix
open InverseExit FloorVisits CrossScale Clock24 ChargeLanding OddCharge

theorem high {x m L : Nat} (h : 2^m*L<x) {i : Nat} (l : i≤m) : L<run x i := by
  have u := OddCharge.ordered x i
  unfold OddCharge.base OddCharge.top at u
  have t : x≤2^i*run x i := Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))) u
  apply Nat.lt_of_mul_lt_mul_left (a:=2^i)
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right L (Nat.pow_le_pow_right (by decide) l))
    (Nat.lt_of_lt_of_le h t)

theorem cut {x m L K A a : Nat} (h : 2^m*L<x) :
    Bill L A K x a ↔ odds x m≤K ∧ Bill L A (K-odds x m) (run x m) a := by
  constructor
  · rintro ⟨b,i,t,u,v,w⟩
    have l : m≤i := Nat.le_of_not_gt fun p => by
      have r := high h (Nat.le_of_lt p)
      rw [u.1] at r
      exact Nat.not_le_of_gt r u.2.1
    have q := splitOdds x m (i-m)
    rw [Nat.add_sub_of_le l] at q
    refine ⟨by omega,b,i-m,t,⟨by rw [←shifted,Nat.add_sub_of_le l,u.1],u.2.1,?_⟩,v,by omega⟩
    intro j p
    rw [← shifted]
    exact u.2.2 _ (by omega)
  · rintro ⟨l,b,i,t,u,v,w⟩
    refine ⟨b,m+i,t,⟨by rw [shifted,u.1],u.2.1,?_⟩,v,by rw [splitOdds];omega⟩
    intro j r
    by_cases p : j<m
    · exact high h (by omega)
    · have a := u.2.2 (j-m) (by omega)
      rwa [← shifted,Nat.add_sub_of_le (by omega)] at a

theorem cell {x m L K A a : Nat} (h : 2^m*L<x) (b : Bill L A K x a) :
    let r := x%2^m
    let s := odds r m
    let z := run x m
    s≤K ∧ Bill L A (K-s) z a ∧ z=run r m+3^s*(x/2^m) ∧
      z%3^s=run r m%3^s ∧ 2^m*z≤3^s*(x+2^m) := by
  obtain ⟨u,v⟩ := DeepFork.shadow (x%2^m) (x/2^m) m
  rw [Nat.mod_add_div] at u v
  obtain ⟨l,k⟩ := (cut h).mp b
  rw [u] at l k
  refine ⟨l,k,v,?_,?_⟩
  · dsimp only;rw [v,Nat.add_mul_mod_self_left]
  · dsimp only
    obtain ⟨c,f,t⟩ := RealWindow.offset x m
    have w := Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)) t
    rw [u] at f w
    rw [Nat.mul_add,f]; exact Nat.add_le_add_left (Nat.le_trans (Nat.le_add_right _ _) w) _

theorem unique {x y m : Nat} (e : x%2^m=y%2^m) (v : run x m=run y m) : x=y := by
  have a := (DeepFork.shadow (x%2^m) (x/2^m) m).2
  have b := (DeepFork.shadow (y%2^m) (y/2^m) m).2
  rw [Nat.mod_add_div,e,v] at a
  rw [Nat.mod_add_div] at b
  have t := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0<3))
    (Nat.add_left_cancel (a.symm.trans b))
  have q := Nat.mod_add_div x (2^m)
  rw [e,t,Nat.mod_add_div] at q
  exact q.symm
#print axioms cut
#print axioms cell
#print axioms unique
end InversePrefix
