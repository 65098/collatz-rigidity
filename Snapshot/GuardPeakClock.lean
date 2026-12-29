-- Lean 4.19 / 4.30-rc2. No density inputs.
import GuardSwitch
namespace GuardPeakClock
open CrossScale Clock24 StableEntry

theorem evenCost {y : Nat} (e : y%2=0) (j : Nat) :
    3^(odds y j)*(y+2) ≤ 2^j*run y j+2*2^(odds y j) ∧
    (0<j → odds y j<j) := by
  induction j with
  | zero => simp [odds,run]
  | succ j ih =>
    rw [odds,run,Nat.pow_succ 2 j,Nat.mul_assoc]
    by_cases h : run y j%2=0
    · rw [h,Nat.add_zero,show 2*T (run y j)=run y j by unfold T;rw [if_pos h];omega]
      exact ⟨ih.1,fun _ => by cases j with
        | zero => simp [odds]
        | succ k => have := ih.2 (by omega);omega⟩
    have pos : 0<j := Nat.pos_of_ne_zero fun l => by subst j; exact h e
    have t := ih.2 pos
    have b := Nat.pow_le_pow_right (by decide : 0<2) (show odds y j+1≤j by omega)
    rw [Nat.pow_succ] at b
    rw [show run y j%2=1 by omega,Nat.pow_succ',Nat.pow_succ 2 (odds y j),
      show 2*T (run y j)=3*run y j+1 by unfold T;rw [if_neg h];omega,
      Nat.mul_assoc 3,Nat.mul_add (2^j),Nat.mul_one,Nat.mul_left_comm (2^j) 3]
    exact ⟨by omega,by omega⟩

theorem loss {a y : Nat} (j : Nat) (low : ∀ i<j, a≤run y i) :
    (3*a)*(2^j*run y j) ≤ (3*a)*(3^(odds y j)*y)+odds y j*(2^j*run y j) := by
  induction j with
  | zero => simp [odds,run]
  | succ j ih =>
    have h := ih (fun i l => low i (by omega))
    rw [odds,run,Nat.pow_succ 2 j,Nat.mul_assoc (2^j)]
    by_cases p : run y j%2=0
    · rw [p,Nat.add_zero,show 2*T (run y j)=run y j by unfold T;rw [if_pos p];omega]
      exact h
    have b := Nat.mul_le_mul_left (2^j) (low j (by omega))
    rw [show run y j%2=1 by omega,Nat.pow_succ',
      show 2*T (run y j)=3*run y j+1 by unfold T;rw [if_neg p];omega,
      Nat.mul_add, Nat.mul_one,Nat.mul_left_comm (2^j) 3,Nat.mul_assoc 3 (3^_),
      Nat.mul_add (3*a),Nat.mul_left_comm (3*a) 3,Nat.mul_left_comm (3*a) 3,
      Nat.succ_mul (odds y j),Nat.mul_add (odds y j),Nat.mul_left_comm (odds y j) 3,
      Nat.mul_assoc 3 a (2^j),Nat.mul_comm a (2^j)]
    have := Nat.zero_le (2^j)
    omega

theorem gap (r : Nat) (p : 2≤r) : 2*2^r<3^r := by
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases h : r=1
    · subst r;decide
    rw [Nat.pow_succ,Nat.pow_succ];have := ih (by omega);omega

theorem deficit {a y r j : Nat} (e : y%2=0) (p : 2≤r)
    (eq : 3^r*(y+1)=2^j*a+1) (hit : run y j=a) : odds y j<r := by
  have b := (evenCost e j).1
  rw [hit] at b
  apply Nat.lt_of_not_ge
  intro h
  have l := Nat.mul_le_mul_right (y+1) (Nat.pow_le_pow_right (by decide : 0<3) h)
  rw [eq] at l
  have t := gap _ (Nat.le_trans p h)
  rw [show y+2=(y+1)+1 by omega,Nat.mul_add _ (y+1),Nat.mul_one] at b
  omega
theorem missing {a y r j : Nat} (p : 2≤r) (eq : 3^r*(y+1)=2^j*a+1)
    (low : ∀ i≤j, a≤run y i) (s : odds y j<r) : 2*a<odds y j := by
  have m := loss (a:=a) (y:=y) j (fun i l => low i (by omega))
  have ge := Nat.mul_le_mul_left (2^j) (low j (Nat.le_refl _))
  have w := Nat.mul_le_mul_right y (Nat.pow_le_pow_right (by decide : 0<3) s)
  rw [Nat.pow_succ',Nat.mul_assoc] at w
  have t := Nat.pow_le_pow_right (by decide : 0<3) p
  rw [Nat.mul_add,Nat.mul_one] at eq
  have q := Nat.mul_lt_mul_of_pos_left (show 3*(3^odds y j*y)<2^j*run y j by omega)
    (show 0<a by by_cases b : a=0; · simp [b] at eq;omega
                 omega)
  rw [← Nat.mul_assoc,Nat.mul_comm a 3] at q
  apply Nat.lt_of_mul_lt_mul_right (a:=2^j*run y j)
  rw [Nat.mul_assoc 3 a (2^j*run y j)] at m
  rw [Nat.mul_assoc]
  omega

theorem toll {a y r j : Nat} (p : 2≤r) (u : y%3≠0) (g : Guard a a)
    (eq : 3^r*(y+1)=2^j*a+1) (hit : run y j=a) :
    2*a<odds y j ∧ odds y j<r ∧ odds y j<j := by
  have jp : 0<j := by
    by_cases b : j=0
    · subst j
      simp [run] at hit
      rw [hit,Nat.pow_zero,Nat.one_mul] at eq
      have l := Nat.mul_le_mul_right (a+1) (Nat.pow_le_pow_right (by decide : 0<3) p)
      rw [eq] at l;omega
    omega
  have ev : y%2=0 := by
    have w : 2∣2^j*a := Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow 2 jp) _
    by_cases h : y%2=0
    · exact h
    have b : 2∣y+1 := by omega
    have t := Nat.dvd_mul_left_of_dvd b (3^r)
    rw [eq] at t;omega
  have s := deficit ev p eq hit
  refine ⟨?_,s,(evenCost ev j).2 jp⟩
  exact missing p eq (fun i l =>
    g 0 _ (j-i) (GateTest.unit y i u) (by rw [← shifted,Nat.add_sub_of_le l,hit];rfl)) s

theorem early {a y r j d : Nat} (p : 2≤r) (u : y%3≠0) (g : Guard a a)
    (eq : 3^r*(y+1)=2^j*a+1) (matchAt : run y d=run (2^j*a) d)
    (le : d≤j) : 2*a<odds y d ∧ odds y d<r ∧ odds y d<d := by
  have c : run y j=a := by
    rw [← Nat.add_sub_of_le le,shifted,matchAt,← shifted,Nat.add_sub_of_le le,PrimitiveRoots.halve]
  have same (k : Nat) (s : k≤j-d) : odds y (d+k)=odds y d := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have w : run y (d+k)=2^(j-(d+k))*a := by
        rw [shifted,matchAt,← shifted]
        have e : 2^j*a=2^(d+k)*(2^(j-(d+k))*a) := by
          rw [← Nat.mul_assoc,← Nat.pow_add,Nat.add_sub_of_le (by omega)]
        rw [e,PrimitiveRoots.halve]
      have v : 2∣2^(j-(d+k))*a := Nat.dvd_mul_right_of_dvd
        (Nat.pow_dvd_pow 2 (by omega : 1≤j-(d+k))) _
      rw [← Nat.add_assoc,odds,ih (by omega),w,Nat.mod_eq_zero_of_dvd v,Nat.add_zero]
  have t := toll p u g eq c
  have b := same (j-d) (Nat.le_refl _)
  rw [Nat.add_sub_of_le le] at b
  have ev : y%2=0 := by
    have w : 2∣2^j*a := Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow 2 (by omega : 1≤j)) _
    by_cases h : y%2=0
    · exact h
    have z := Nat.dvd_mul_left_of_dvd (show 2∣y+1 by omega) (3^r)
    rw [eq] at z;omega
  have pos : 0<d := by
    by_cases h : d=0
    · rw [h,odds] at b;omega
    omega
  exact ⟨by omega,by omega,(evenCost ev d).2 pos⟩
#print axioms early
end GuardPeakClock
