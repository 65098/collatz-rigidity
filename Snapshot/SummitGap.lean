-- Lean 4.19 / 4.30-rc2. GuardImpostor only. Distances between 3^n-1 sites.
import GuardImpostor
namespace SummitGap
open CrossScale Clock24 OddCharge

theorem strict {x j : Nat} (e : x%2=0) (l : 0<j) :
    3^odds x j*(x+1)<2^j*(run x j+1) := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [odds,run,Nat.pow_add,Nat.pow_succ,Nat.mul_assoc (2^j)]
    by_cases b : run x j%2=0
    · rw [b,Nat.pow_zero,Nat.mul_one]
      by_cases z : j=0
      · subst j;simp [T,e,run,odds];omega
      exact Nat.lt_trans (ih (by omega)) (Nat.mul_lt_mul_of_pos_left
        (by rw [T,if_pos b];omega) (Nat.pow_pos (by decide)))
    · have s : run x j%2=1 := by omega
      have g := ih (by by_cases y : j=0; · subst j;exact (b e).elim
                       omega)
      rw [s,Nat.pow_one,show 2*(T (run x j)+1)=3*(run x j+1) by rw [T,if_neg b];omega,
        Nat.mul_comm _ 3,Nat.mul_assoc,Nat.mul_left_comm (2^j)]
      exact Nat.mul_lt_mul_of_pos_left g (by decide)

theorem gap {n m j : Nat} (t : 0<j)
    (e : run (3^n-1) j=3^m-1) :
    ∃ p h, p=odds (3^n-1) j ∧ p+h=j ∧
      3^(p+n)+3^m≤2^j*3^m ∧ 3^m<3^p*2^h ∧ 3^n<2^(j+h) := by
  let x := 3^n-1
  have v : 0<3^n := Nat.pow_pos (by decide)
  have w : 0<3^m := Nat.pow_pos (by decide)
  have b : x%2=0 := by
    have a (k : Nat) : 3^k%2=1 := by
      induction k with
      | zero => rfl
      | succ k ih => rw [Nat.pow_succ];omega
    have := a n;unfold x;omega
  obtain ⟨p,h,r,d,g⟩ := GuardImpostor.cap x j
  have k := strict b t
  change run x j=_ at e
  rw [e,Nat.sub_add_cancel w,← r,show x+1=3^n by unfold x;omega,← Nat.pow_add] at k
  rw [e,Nat.sub_add_cancel w] at g
  have u : 3^m≤3^(p+n) := by
    have f : run x j+1≤3^(odds x j)*(x+1) := by
      clear e t d g k r
      induction j with
      | zero => simp [run,odds]
      | succ j ih =>
        rw [run,odds,Nat.pow_add,Nat.mul_comm _ (3^(_%2)),Nat.mul_assoc]
        apply Nat.le_trans _ (Nat.mul_le_mul_left _ ih)
        unfold T;split <;> rename_i q
        · rw [q];simp;omega
        · rw [show run x j%2=1 by omega];simp;omega
    rw [e,Nat.sub_add_cancel w,← r,show x+1=3^n by unfold x;omega,← Nat.pow_add] at f
    exact f
  have mn : m≤p+n := by
    by_cases q : m≤p+n
    · exact q
    have t0 := Nat.pow_le_pow_right (by decide : 0<3) (by omega : p+n+1≤m)
    rw [Nat.pow_succ] at t0;omega
  have a : 3^(p+n)+3^m≤2^j*3^m := by
    obtain ⟨i,o⟩ := Nat.pow_dvd_pow 3 mn
    rw [o,Nat.mul_comm (2^j)] at k
    have := Nat.lt_of_mul_lt_mul_left k
    rw [o,Nat.mul_comm (2^j),← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ this
  have c : 3^m<3^p*2^h := by
    rw [Nat.mul_add,show 3^p*x=3^(p+n)-3^p by
      unfold x;rw [Nat.mul_sub,Nat.mul_one,← Nat.pow_add]] at g
    have f : 0<3^p := Nat.pow_pos (by decide)
    have y := Nat.pow_le_pow_right (by decide : 0<3) (Nat.le_add_right p n)
    omega
  refine ⟨p,h,r,d,a,c,?_⟩
  rw [Nat.pow_add] at k
  apply Nat.lt_of_mul_lt_mul_left (a:=3^p)
  rw [Nat.pow_add]
  exact Nat.lt_trans k (by rw [Nat.mul_left_comm (3^p)];exact Nat.mul_lt_mul_of_pos_left c (Nat.pow_pos (by decide)))

theorem exp {b i j : Nat} (p : 0<b) (h : b^i<b^j) : i<j :=
  Nat.lt_of_not_ge fun l => Nat.not_lt_of_ge (Nat.pow_le_pow_right p l) h

theorem upward {n m j : Nat} (l : n<m) (t : 0<j)
    (e : run (3^n-1) j=3^m-1) : 38*n<33*j := by
  obtain ⟨p,h,r,d,_,_,s⟩ := gap t e
  have cmp (k : Nat) (f : 3^n<2^k) : 19*n<12*k := by
    apply exp (by decide : 0<2)
    rw [Nat.pow_mul,Nat.mul_comm 12,Nat.pow_mul 2 k]
    apply Nat.lt_of_le_of_lt (Nat.pow_le_pow_left (by decide : 2^19≤3^12) n)
    rw [← Nat.pow_mul,Nat.mul_comm 12,Nat.pow_mul]
    exact Nat.pow_lt_pow_left f (by decide)
  by_cases b : 3^n<2^h
  · have := cmp h b;omega
  have z : 2^j<3^p := by
    obtain ⟨u,v,g,q,w⟩ := GuardImpostor.cap (3^n-1) j
    have f : u=p := by omega
    have k : 0<3^m := Nat.pow_pos (by decide)
    rw [e,Nat.sub_add_cancel k,f,show v=h by omega] at w
    have a := Nat.pow_le_pow_right (by decide : 0<3) l
    rw [Nat.pow_succ] at a
    have y := Nat.mul_lt_mul_of_pos_left
      (by omega : 3^n-1+2^h<3^m) (show 0<3^p from Nat.pow_pos (by decide))
    exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt w y)
  have f : 5*j<8*p := by
    apply exp (by decide : 0<3)
    rw [Nat.pow_mul,Nat.mul_comm 8,Nat.pow_mul 3 p]
    apply Nat.lt_trans (Nat.pow_lt_pow_left (by decide : 3^5<2^8) (Nat.ne_of_gt t))
    rw [← Nat.pow_mul,Nat.mul_comm 8,Nat.pow_mul]
    exact Nat.pow_lt_pow_left z (by decide)
  have := cmp _ s
  omega
#print axioms gap
#print axioms upward
end SummitGap
