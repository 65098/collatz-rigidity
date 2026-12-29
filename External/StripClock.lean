-- Lean 4.30.0-rc2. Simultaneous window for every sufficiently shallow crossing.
import StripNoise
namespace StripClock
open StripNoise IslandRestart IslandLadder Clock24 CrossScale ChargeLanding

theorem first_le {d D x t u : ℕ} (p : First d x t) (q : First D x u) (v : d≤D) : t≤u := by
  by_contra! w
  exact p.2 _ w ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0<2) v)).trans q.1)

theorem march {k h d x u : ℕ} (f : ¬Fail k h x) (a : First d x u)
    (b : u≤6*d) (n : ℕ) (g : d+n*k+6*k≤h) :
    ∃ v, First (d+n*k) x v ∧ v≤u+6*(n*k) := by
  induction n with
  | zero => exact ⟨u,by simpa using a,by simp⟩
  | succ n ih =>
    rw [Nat.succ_mul] at g ⊢
    obtain ⟨v,r,l⟩ := ih (by omega)
    have m : GuardClockWall.Good (6*k) (run x v) :=
      fun e => f ⟨d+n*k,by omega,v,by omega,r,e⟩
    obtain ⟨w,q,j,_⟩ := advance r m
    rw [← add_assoc]
    exact ⟨w,q,by omega⟩

theorem traverse {k h D x t : ℕ} (p : 0<k) (f : ¬Fail k h x) (c : ¬noiseK k h x)
    (e : D+7*k≤h) (a : First D x t) (n : ℕ) {d u : ℕ} (l : d≤D) (g : First d x u)
    (b : u≤6*d) (r : 7^n*(D-d)<8^n) :
    2*odds x t+u≤2*odds x u+t+n*radius h ∧
    2*odds x u+t≤2*odds x t+u+n*radius h := by
  induction n generalizing d u with
  | zero =>
    simp only [pow_zero,one_mul] at r
    have v := first_le g a l
    have w := first_le a g (by omega)
    rw [show u=t by omega];omega
  | succ n ih =>
    let j := (D-d)/(8*k)+1
    have hi : 8*(j*k)≤D-d+8*k := by
      unfold j;rw [Nat.succ_mul ((D-d)/(8*k)) k,mul_comm ((D-d)/(8*k)) k]
      have := Nat.div_mul_le_self (D-d) (8*k)
      rw [mul_comm _ (8*k),mul_assoc] at this;omega
    have lo : D-d≤8*(j*k) := by
      have m := Nat.mod_add_div (D-d) (8*k)
      have w := Nat.mod_lt (D-d) (by omega : 0<8*k)
      unfold j;rw [Nat.succ_mul ((D-d)/(8*k)) k,mul_comm ((D-d)/(8*k)) k]
      rw [mul_assoc 8 k] at m
      omega
    obtain ⟨v,q,m⟩ := march f g b j (by omega)
    let y := min D (d+j*k)
    have z : ∃ w, First y x w ∧ w≤v ∧ w≤6*y ∨ First y x w ∧ w=t ∧ w≤v := by
      rcases le_total D (d+j*k) with s|s
      · rw [show y=D from min_eq_left s]
        exact ⟨t,.inr ⟨a,rfl,first_le a q s⟩⟩
      rw [show y=d+j*k from min_eq_right s]
      exact ⟨v,.inl ⟨q,le_rfl,by omega⟩⟩
    obtain ⟨w,Z⟩ := z
    have G : First y x w := Z.elim And.left And.left
    have A : w≤v := Z.elim (fun c => c.2.1) (fun c => c.2.2)
    have U := first_le g G (show d≤y by unfold y;omega)
    have B : ¬event h d (run x u) := fun o => c ⟨d,by omega,u,by omega,g,o⟩
    have S : 2*odds (run x u) (w-u) ≤ w-u+radius h ∧
        w-u ≤ 2*odds (run x u) (w-u)+radius h := by
      exact ⟨le_of_not_gt fun s => B ⟨w-u,by omega,.inl s⟩,
        le_of_not_gt fun s => B ⟨w-u,by omega,.inr s⟩⟩
    have J := splitOdds x u (w-u)
    rw [Nat.add_sub_of_le U] at J
    rw [Nat.succ_mul n (radius h)]
    rcases Z with R|R
    · have e1 : 8*(D-y)≤7*(D-d) := by unfold y;omega
      have e2 : 7^n*(D-y)<8^n := by
        apply Nat.lt_of_mul_lt_mul_left (a:=8)
        rw [pow_succ,pow_succ',mul_assoc] at r
        have x1 := Nat.mul_le_mul_left (7^n) e1
        rw [mul_left_comm] at x1
        exact lt_of_le_of_lt x1 r
      have h1 := ih (show y≤D from min_le_left _ _) G R.2.2 e2
      omega
    rw [R.2.1] at J U S;omega

def width (h : ℕ) := (8*(h.log2+1))*radius h
def span (h : ℕ) := 10*width h+7
def Slot (h D t : ℕ) := ∃ s : ℕ, 3^s*2^D≤2^t ∧ 2^t≤2*(3^s*2^D) ∧
    2*s≤t+width h ∧ t≤2*s+width h

theorem place {k h D x t : ℕ} (p : 0<k) (f : ¬Fail k h x) (c : ¬noiseK k h x)
    (e : D+7*k≤h) (a : First D x t) : Slot h D t := by
  have b : 7^(8*(h.log2+1))*(D-0)<8^(8*(h.log2+1)) := by
    have l : D-0<2^(h.log2+1) := by have := Nat.lt_log2_self (n:=h);omega
    apply (Nat.mul_lt_mul_of_pos_left l (by positivity : 0<7^(8*(h.log2+1)))).trans_le
    rw [pow_mul,← mul_pow,pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  have z := traverse p f c e a (8*(h.log2+1)) (Nat.zero_le _)
    (by simp [First,Hit,odds] : First 0 x 0) le_rfl b
  simp only [odds,Nat.add_zero,Nat.mul_zero,Nat.zero_add] at z
  exact ⟨_,a.1,before a,z⟩

theorem gap {h D t u : ℕ} (a : Slot h D t) (b : Slot h D u) : u<t+span h := by
  obtain ⟨s,w,_,_,z⟩ := a
  obtain ⟨r,_,v,y,_⟩ := b
  have i : 2^u*3^s≤2*3^r*2^t := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos D)
    calc
      _ = 2^u*(3^s*2^D) := by ring
      _ ≤ 2^u*2^t := Nat.mul_le_mul_left _ w
      _ ≤ 2*(3^r*2^D)*2^t := Nat.mul_le_mul_right _ v
      _ = _ := by ring
  by_cases l : r≤s
  · have b : u≤t+1 := by
      have e := (Nat.mul_le_mul_left (2^u) (Nat.pow_le_pow_right (by decide : 0<3) l)).trans i
      rw [mul_right_comm 2 (3^r),← pow_succ'] at e
      have := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
        (Nat.le_of_mul_le_mul_right e (by positivity : 0<3^r))
      assumption
    unfold span;omega
  have m : 2^(3*u+5*s) ≤ 2^(3+5*r+3*t) := by
    have L : s≤r := by omega
    rw [← Nat.add_sub_of_le L,pow_add,mul_left_comm 2,← mul_assoc] at i
    have g : 2^u≤2*3^(r-s)*2^t := by
      apply Nat.le_of_mul_le_mul_right _ (by positivity : 0<3^s)
      apply i.trans;exact le_of_eq (by ring)
    have x := Nat.pow_le_pow_left g 3
    rw [mul_pow,mul_pow,← pow_mul,← pow_mul,← pow_mul,mul_comm (r-s),pow_mul 3] at x
    have m := x.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (by decide : 3^3≤2^5) (r-s))))
    rw [← pow_mul,← pow_add,← pow_add] at m
    have := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp m
    apply Nat.pow_le_pow_right (by decide);omega
  have := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp m
  unfold span;omega

theorem window (h D : ℕ) : ∃ A : ℕ, ∀ t, Slot h D t → A≤t ∧ t<A+span h := by
  by_cases l : ∃ t, Slot h D t
  · obtain ⟨A,p,m⟩ := FloorUnion.least l
    exact ⟨A,fun t b => ⟨m t b,gap p b⟩⟩
  exact ⟨0,fun t a => False.elim (l ⟨t,a⟩)⟩

#print axioms traverse
#print axioms place
#print axioms window
end StripClock
