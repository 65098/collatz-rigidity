-- Lean 4.19 / 4.30-rc2. Finite two-clock Guard checks.
import Proofs.ClockResidue
import StableEntry
namespace GuardImpostor
open CrossScale Clock24 OddCharge StableEntry

theorem cap (x t : Nat) :
    ∃ s h, s=odds x t ∧ s+h=t ∧
      2^t*(run x t+1)≤3^s*(x+2^h) := by
  induction t with
  | zero => exact ⟨0,0,rfl,rfl,by simp [run]⟩
  | succ t ih =>
    obtain ⟨s,h,e,d,g⟩ := ih
    rw [run,odds]
    by_cases o : run x t%2=0
    · refine ⟨s,h+1,by omega,by omega,?_⟩
      have v : 2^t≤3^s*2^h := by
        rw [← d,Nat.pow_add]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)
      rw [Nat.pow_succ,Nat.mul_assoc,show 2*(T (run x t)+1)=run x t+1+1 by simp [T,o];omega,
        Nat.mul_add (2^t) _ 1,Nat.mul_one,Nat.pow_succ,Nat.mul_add (3^s),← Nat.mul_assoc (3^s)]
      rw [Nat.mul_add (3^s)] at g
      omega
    · refine ⟨s+1,h,by omega,by omega,?_⟩
      rw [Nat.pow_succ,Nat.mul_assoc,show 2*(T (run x t)+1)=3*(run x t+1) by
        unfold T;split <;> omega,Nat.mul_left_comm,Nat.pow_succ',Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ g

theorem climb {a t : Nat} (h : 2^t ∣ a+1) : 2^t*(run a t+1)=3^t*(a+1) := by
  induction t generalizing a with
  | zero => simp [run]
  | succ t ih =>
    obtain ⟨d,e⟩ := h
    rw [Nat.pow_succ',Nat.mul_assoc] at e
    have g : T a+1=3*(2^t*d) := by unfold T;split <;> omega
    have v := ih (a:=T a) ⟨3*d,by rw [g,Nat.mul_left_comm]⟩
    rw [Nat.add_comm t 1,shifted,show run a 1=T a from rfl,Nat.pow_add,Nat.pow_one,
      Nat.mul_assoc,v,g,e,Nat.pow_add,Nat.pow_one]
    ac_rfl

theorem pair (n : Nat) : run 1 n=1 ∨ run 1 n=2 := by
  induction n with
  | zero => exact .inl rfl
  | succ n ih => rw [run];rcases ih with h|h <;> rw [h] <;> decide

theorem gap (h : Nat) : 0<h → 2+2^h<2*3^h := by
  induction h with
  | zero => omega
  | succ h ih =>
    by_cases u : h=0
    · subst h;decide
    rw [Nat.pow_succ,Nat.pow_succ,← Nat.mul_assoc];omega

theorem window {a w t : Nat} (p : 1<a) (f : 2^t ∣ a+1) (e : run w t=run a t) :
    ∃ h, 3^h*(a-1)<w ∧ w<3^h*(a+1) ∧ (h=0 ∨ 3^h*(a-1)+2<w) := by
  obtain ⟨s,h,r,d,g⟩ := cap w t
  have j := ordered w t
  unfold base top at j
  rw [← r] at j
  have m : 2^t*(run w t+1)=3^s*(3^h*(a+1)) := by
    rw [e,climb f,← Nat.mul_assoc,← Nat.pow_add,d]
  rw [m] at g
  have q := Nat.le_of_mul_le_mul_left g (Nat.pow_pos (by decide))
  have l : w<3^h*(a+1) := by
    apply Nat.lt_of_mul_lt_mul_left (a:=3^s)
    rw [← m,Nat.mul_add,Nat.mul_one]
    have : 0<2^t := Nat.pow_pos (by decide)
    omega
  have u : 3^h*(a+1)=3^h*(a-1)+2*3^h := by
    conv => lhs;rw [show a+1=a-1+2 by omega,Nat.mul_add,Nat.mul_comm (3^h) 2]
  by_cases b : h=0
  · subst h;exact ⟨0,by simp at *;omega,l,.inl rfl⟩
  · have := gap h (by omega)
    exact ⟨h,by omega,l,.inr (by omega)⟩

theorem blocker {a y k h : Nat} (p : 1<a) (l : y<a) (g : 3^k ∣ a-1)
    (lo : 3^h*(a-1)<run y k) (hi : run y k<3^h*(a+1))
    (far : h=0 ∨ 3^h*(a-1)+2<run y k) : False := by
  have ok : odds y k≤k := by
    clear g lo hi far
    induction k with
    | zero => exact Nat.le_refl _
    | succ n ih => rw [odds];omega
  obtain ⟨D,r⟩ := Nat.dvd_trans (Nat.pow_dvd_pow 3 ok) g
  let d := 3^h*D
  have eq : 3^h*(a-1)=3^(odds y k)*d := by rw [r,Nat.mul_left_comm]
  have z : 2^k*d<y := by
    apply Nat.lt_of_not_ge
    intro b
    rcases Nat.eq_or_lt_of_le b with b|b
    · have t := (DeepFork.shadow 0 d k).2
      have v : run 0 k=0 := by
        suffices s : ∀ n, run 0 n=0 from s k
        intro n
        induction n with
        | zero => rfl
        | succ k ih => rw [run,ih];rfl
      rw [Nat.zero_add,← b,v,Nat.zero_add] at t
      have w := (DeepFork.shadow 0 d k).1
      rw [Nat.zero_add,← b] at w
      rw [eq,w] at lo
      omega
    · have := ClockResidue.blockBound y k d b
      omega
  let u := y-2^k*d
  have e : u+2^k*d=y := Nat.sub_add_cancel (Nat.le_of_lt z)
  obtain ⟨m,v⟩ := DeepFork.shadow u d k
  rw [e] at m v
  rw [← m,← eq] at v
  have c : 2^k*3^h<3^(odds y k) := by
    apply Nat.lt_of_mul_lt_mul_right (a:=a-1)
    rw [Nat.mul_assoc,eq,Nat.mul_left_comm]
    apply Nat.mul_lt_mul_of_pos_left (by omega) (Nat.pow_pos (by decide))
  have q : u=1 := by
    have j := ordered u k
    unfold base top at j
    rw [← m] at j
    have b : run u k<3^h*2 := by
      rw [show a+1=a-1+2 by omega,Nat.mul_add] at hi;omega
    have t := Nat.le_trans j (Nat.mul_le_mul_left (2^k) (Nat.le_of_lt b))
    rw [← Nat.mul_assoc] at t
    have w := Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt t (Nat.mul_lt_mul_of_pos_right c (by decide : 0<2)))
    omega
  rw [q] at v
  have x := pair k
  have h0 : h=0 := by omega
  subst h
  simp only [Nat.pow_zero,Nat.one_mul] at hi v
  have g0 : run 1 k=1 := by omega
  have j := ordered 1 k
  unfold base top at j
  rw [g0,Nat.mul_one,Nat.mul_one] at j
  rw [q] at m
  rw [m,Nat.pow_zero,Nat.mul_one] at c
  omega

theorem check {a t j y : Nat} (p : 1<a) (f : 2^t ∣ a+1) (l : y<a)
    (g : 3^(j-t) ∣ a-1) (e : run y j=run a t) : False := by
  by_cases b : t≤j
  · rw [← Nat.sub_add_cancel b,shifted] at e
    obtain ⟨h,i,w,d⟩ := window p f e
    exact blocker p l g i w d
  · have v := cap y j
    obtain ⟨s,h,r,d,q⟩ := v
    have u : 2^j*(run y j+1)≤3^j*(y+1) := by
      apply Nat.le_trans q
      conv => rhs; rw [← d,Nat.pow_add,Nat.mul_assoc]
      apply Nat.mul_le_mul_left
      rw [Nat.mul_add,Nat.mul_one]
      exact Nat.add_le_add (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide)))
        (Nat.pow_le_pow_left (by decide) _)
    have w := Nat.mul_le_mul_left (2^(t-j)) u
    rw [← Nat.mul_assoc,← Nat.pow_add,Nat.sub_add_cancel (by omega),e,climb f] at w
    have z := Nat.le_trans w (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 2≤3) (t-j)))
    rw [← Nat.mul_assoc,← Nat.pow_add,Nat.sub_add_cancel (by omega)] at z
    have := Nat.le_of_mul_le_mul_left z (Nat.pow_pos (by decide))
    omega
#print axioms check

theorem binary (u n : Nat) (p : u%2=1) : ∃ c q, c≤2^n ∧ u*c=1+2^n*q := by
  induction n with
  | zero => exact ⟨1,u-1,by decide,by simp;omega⟩
  | succ n ih =>
    obtain ⟨c,q,bc,e⟩ := ih
    by_cases b : q%2=0
    · exact ⟨c,q/2,by rw [Nat.pow_succ];omega,by rw [Nat.pow_succ,Nat.mul_assoc,show 2*(q/2)=q by omega,e]⟩
    · refine ⟨c+2^n,(q+u)/2,by rw [Nat.pow_succ];omega,?_⟩
      rw [Nat.pow_succ,Nat.mul_assoc,show 2*((q+u)/2)=q+u by omega,Nat.mul_add u,e,
        Nat.mul_add,Nat.mul_comm u];omega

theorem ternary (v w n : Nat) (p : w%3=1) (l : 2≤v) :
    ∃ m d, m<3^n ∧ v+w*m=2+3^n*d := by
  induction n with
  | zero => exact ⟨0,v-2,by decide,by simp;omega⟩
  | succ n ih =>
    obtain ⟨m,d,bm,e⟩ := ih
    have f : ∃ i, i≤2 ∧ (d+w*i)%3=0 := by
      by_cases b : d%3=0
      · exact ⟨0,by decide,by simpa⟩
      by_cases a : d%3=1
      · exact ⟨2,by decide,by omega⟩
      exact ⟨1,by decide,by omega⟩
    obtain ⟨i,bi,g⟩ := f
    refine ⟨m+3^n*i,(d+w*i)/3,by rw [Nat.pow_succ];have := Nat.mul_le_mul_left (3^n) bi;omega,?_⟩
    rw [Nat.pow_succ,Nat.mul_assoc,show 3*((d+w*i)/3)=d+w*i by omega,Nat.mul_add w,
      ← Nat.add_assoc,e,Nat.mul_add,Nat.mul_left_comm w];omega

theorem construct (r : Nat) (p : 0<r) :
    ∃ a, a<2^(10*r) ∧ 1<a ∧ a%3≠0 ∧ 2^(2*r) ∣ a+1 ∧ 3^(2*r) ∣ a-1 ∧ run a (2*r+4*r)<a := by
  have odd : 3^(2*r)%2=1 := by
    clear p
    rw [Nat.pow_mul]
    induction r with
    | zero => rfl
    | succ r ih => rw [Nat.pow_succ];omega
  obtain ⟨c,q,bc,e⟩ := binary _ (4*r) odd
  have cp : 0<c := by
    by_cases u : c=0
    · rw [u,Nat.mul_zero] at e;omega
    omega
  have u : (2^(2*r)*2^(4*r))%3=1 := by
    rw [← Nat.pow_add,show 2*r+4*r=6*r by omega,Nat.pow_mul]
    clear p cp e odd bc
    induction r with
    | zero => rfl
    | succ r ih => rw [Nat.pow_succ];omega
  have t : 4≤2^(2*r) := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 2≤2*r)
  have j := Nat.le_mul_of_pos_right (2^(2*r)) cp
  obtain ⟨m,d,bm,l⟩ := ternary _ _ (2*r) u (by omega : 2≤2^(2*r)*c)
  let C := c+2^(4*r)*m
  let a := 2^(2*r)*C-1
  have g : 2^(2*r)*C=2+3^(2*r)*d := by unfold C;rw [Nat.mul_add,← Nat.mul_assoc];exact l
  have b : a+1=2^(2*r)*C := by unfold a;omega
  have v : a-1=3^(2*r)*d := by omega
  have z : 3^(2*r) ∣ a-1 := ⟨_,v⟩
  have unit : a%3≠0 := by
    obtain ⟨i,h⟩ := Nat.dvd_trans (Nat.pow_dvd_pow 3 (by omega : 1≤2*r)) z
    rw [Nat.pow_one] at h;omega
  have h : 2^(2*r) ∣ a+1 := ⟨_,b⟩
  have size : a<2^(10*r) := by
    have f0 := Nat.mul_le_mul_left (2^(4*r)) (show m+1≤3^(2*r) by omega)
    rw [Nat.mul_succ] at f0
    have f1 : C≤2^(4*r)*3^(2*r) := by unfold C;omega
    have f2 : 3^(2*r)≤2^(4*r) := by
      rw [show 4*r=2*(2*r) by omega,Nat.pow_mul 2 2]
      exact Nat.pow_le_pow_left (by decide) _
    have f3 := Nat.mul_le_mul_left (2^(2*r)) (Nat.le_trans f1 (Nat.mul_le_mul_left _ f2))
    rw [← Nat.pow_add,← Nat.pow_add,show 2*r+(4*r+4*r)=10*r by omega] at f3
    omega
  refine ⟨a,size,by omega,unit,h,z,?_⟩
  let Q := q+3^(2*r)*m
  have s : 3^(2*r)*C=1+2^(4*r)*Q := by
    unfold C Q
    rw [Nat.mul_add,e,Nat.mul_add,Nat.mul_left_comm (3^(2*r))];omega
  have y := climb h
  rw [b,Nat.mul_left_comm (3^(2*r)),s] at y
  have f := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) y
  rw [shifted,show run a (2*r)=2^(4*r)*Q by omega,PrimitiveRoots.halve]
  have k : 3^(2*r)≤2^(4*r) := by
    rw [show 4*r=2*(2*r) by omega,Nat.pow_mul 2 2]
    exact Nat.pow_le_pow_left (by decide) _
  have w := Nat.mul_le_mul_right C k
  have qa : Q<C := Nat.lt_of_mul_lt_mul_left (by omega : 2^(4*r)*Q<2^(4*r)*C)
  have := Nat.mul_le_mul_right C t
  omega

theorem delayed (r : Nat) (p : 0<r) :
    ∃ a, 2^(2*r)≤a+1 ∧ a<2^(10*r) ∧ 1<a ∧ a%3≠0 ∧
      (∀ t≤2*r, ∀ j≤t+2*r, ∀ y<a, run y j≠run a t) ∧
      run a (6*r)<a ∧ ¬Guard a a := by
  obtain ⟨a,b,g,u,h,v,l⟩ := construct r p
  rw [show 2*r+4*r=6*r by omega] at l
  refine ⟨a,Nat.le_of_dvd (by omega) h,b,g,u,?_,l,?_⟩
  · intro t d j k y w e
    exact check g (Nat.dvd_trans (Nat.pow_dvd_pow 2 d) h) w
      (Nat.dvd_trans (Nat.pow_dvd_pow 3 (by omega : j-t≤2*r)) v) e
  · intro s
    exact Nat.not_lt_of_ge (s (6*r) _ 0 (GateTest.unit _ _ u) rfl) l
#print axioms construct
#print axioms delayed
end GuardImpostor
