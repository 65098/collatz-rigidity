import GateTest
import DeepFork
namespace SlowCylinder
open CrossScale Clock24 GateTest

theorem six (j : Nat) : 0<run 6 j ∧ run 6 j≤8 ∧ j≤2*odds 6 j+6 := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases p : j<8
    · have h : (List.range 8).all (fun i => decide (0<run 6 i ∧ run 6 i≤8 ∧ i≤2*odds 6 i+6)) = true := by decide
      exact of_decide_eq_true (List.all_eq_true.mp h j (List.mem_range.mpr p))
    have e : run 6 j = run 6 (j-2) ∧ odds 6 j=odds 6 (j-2)+1 := by
      have h : run 6 8=run 6 6 := by decide
      have g : odds 6 8=odds 6 6+1 := by decide
      rw [show j-2=6+(j-8) by omega]
      conv => lhs; lhs; rhs; rw [show j=8+(j-8) by omega]
      rw [shifted,shifted 6 6,h]
      constructor
      · rfl
      conv => lhs; rhs; rw [show j=8+(j-8) by omega]
      rw [ChargeLanding.splitOdds,ChargeLanding.splitOdds 6 6,h,g]
      omega
    have := ih (j-2) (by omega)
    omega

theorem large (k L m j : Nat) (_p : 0<m) (h : 4*L+8≤k) (q : j≤k) :
    2^(2*L)*m < run (2^k*m+6) j ∧ ∃ c, run (2^k*m+6) j = m*c+run 6 j := by
  have e : run (2^k*m+6) j = (3^(odds 6 j)*2^(k-j))*m+run 6 j := by
    rw [Nat.add_comm (2^k*m),show 2^k*m = 2^j*(2^(k-j)*m) by
      rw [← Nat.mul_assoc,← Nat.pow_add,Nat.add_sub_of_le q],(DeepFork.shadow _ _ _).2,
      ← Nat.mul_assoc,Nat.add_comm]
  have a := six j
  have u := Nat.pow_le_pow_right (by decide : 0<2) (show 2*L≤odds 6 j+(k-j) by omega)
  rw [Nat.pow_add] at u
  have b := Nat.le_trans u (Nat.mul_le_mul_right (2^(k-j))
    (Nat.pow_le_pow_left (by decide : 2≤3) (odds 6 j)))
  have v := Nat.mul_le_mul_right m b
  exact ⟨by omega,_,by rw [e,Nat.mul_comm _ m]⟩

theorem digits (m c d s : Nat) (p : 0<d) (g : d≤8) :
    ∃ a b, 0<b ∧ b≤8*4^s ∧ 2^s*run (m*c+d) s=m*a+b := by
  induction s with
  | zero => exact ⟨c,d,p,by simpa using g,by simp [run]⟩
  | succ s ih =>
    obtain ⟨a,b,r,v,e⟩ := ih
    rw [run,Nat.pow_succ 2,Nat.mul_assoc (2^s),Nat.pow_succ 4]
    let z := run (m*c+d) s
    by_cases h : z%2=0
    · have f : 2*T z=z := by unfold T;split <;> omega
      refine ⟨a,b,r,?_,?_⟩
      · omega
      · rw [show 2*T (run (m*c+d) s)=z from f];exact e
    · have f : 2*T z=3*z+1 := by unfold T;split <;> omega
      have w := Nat.pow_le_pow_left (by decide : 2≤4) s
      refine ⟨3*a,3*b+2^s,Nat.add_pos_left (Nat.mul_pos (by decide) r) _,by omega,?_⟩
      change 2^s*(2*T z)=_
      rw [f,Nat.mul_add,Nat.mul_left_comm (2^s) 3,Nat.mul_one]
      change 2^s*z=m*a+b at e
      rw [e,Nat.mul_left_comm m 3];omega

theorem upper (m i : Nat) : run m i ≤ 2^i*m := by
  induction i with
  | zero => simp [run]
  | succ i ih =>
    rw [run,Nat.pow_succ,Nat.mul_comm (2^i) 2,Nat.mul_assoc]
    unfold T;split <;> omega

theorem delay (k L m i j : Nat) (h : 4*L+8≤k) (p : 8*4^L<m)
    (hi : i≤k+L) (hj : j≤k+L) :
    run (2^k*m) i ≠ run (2^k*m+6) j := by
  let y := 2^k*m+6
  have pm : 0<m := by omega
  have tail (s : Nat) (e : s≤k+L) : 2^L*m<run y s ∧ ¬m ∣ run y s := by
    let a := min k s
    let b := s-a
    have l : a≤k := by unfold a;omega
    have t : b≤L := by unfold b a;omega
    have f : s=a+b := by unfold b a;omega
    obtain ⟨v,c,g⟩ := large k L m a pm h l
    change 2^(2*L)*m < run y a at v
    change run y a=m*c+run 6 a at g
    rw [f,shifted]
    constructor
    · have w : run y a ≤ 2^b*run (run y a) b := by
        have u := OddCharge.ordered (run y a) b
        have r := Nat.mul_le_mul_right (run y a)
          (show 1 ≤ 3^(odds (run y a) b) from Nat.pow_pos (by decide))
        rw [Nat.one_mul] at r
        exact Nat.le_trans r u
      rw [Nat.two_mul,Nat.pow_add,Nat.mul_assoc] at v
      apply Nat.lt_of_mul_lt_mul_left (a:=2^L)
      exact Nat.lt_of_lt_of_le v (Nat.le_trans w (Nat.mul_le_mul_right _
        (Nat.pow_le_pow_right (by decide : 0<2) t)))
    rw [g]
    obtain ⟨u,r,o,z,w⟩ := digits m c (run 6 a) b (six a).1 (six a).2.1
    have q := Nat.mul_le_mul_left 8 (Nat.pow_le_pow_right (by decide : 0<4) t)
    intro bad
    have d := Nat.dvd_mul_left_of_dvd bad (2^b)
    rw [w] at d
    have dr := Nat.dvd_sub d (Nat.dvd_mul_right m u)
    rw [Nat.add_sub_cancel_left] at dr
    have := Nat.le_of_dvd o dr
    omega
  have z := tail j hj
  have even (s : Nat) (l : s≤k) : run (2^k*m) s=2^(k-s)*m := by
    have w := (DeepFork.shadow 0 (2^(k-s)*m) s).2
    have n : run 0 s=0 ∧ odds 0 s=0 := by
      clear l w
      induction s with
      | zero => exact ⟨rfl,rfl⟩
      | succ s ih =>
        have v := ih
        rw [odds,run,v.1,v.2];decide
    rw [Nat.zero_add,← Nat.mul_assoc,← Nat.pow_add,Nat.add_sub_of_le l,n.1,n.2] at w
    simpa using w
  by_cases a : i≤k
  · rw [even i a]
    intro u
    apply z.2
    rw [← show 2^(k-i)*m=run y j from u]
    exact Nat.dvd_mul_left _ _
  have q := even k (by omega)
  simp at q
  rw [show i=k+(i-k) by omega,shifted,q]
  have w := Nat.le_trans (upper m (i-k)) (Nat.mul_le_mul_right m
    (Nat.pow_le_pow_right (by decide : 0<2) (show i-k≤L by omega)))
  exact Nat.ne_of_lt (Nat.lt_of_le_of_lt w z.1)
#print axioms delay
end SlowCylinder
