-- Lean 4.19 and 4.30-rc2. No density or convergence hypothesis.
import GuardRunWindow
namespace GuardRunBoundary
open CrossScale Clock24 GateTest GuardSwitch StableEntry GuardTwoRuns

-- Number of blocks, source, target, total clock. Empty odd or even parts allowed.
inductive Path : Nat → Nat → Nat → Nat → Prop where
 | stop (x) : Path 0 x x 0
 | step {r h j q b z i : Nat} (e : 2^j*b+1=3^h*q)
     (p : Path r b z i) : Path (r+1) (2^h*q-1) z (h+j+i)

theorem sound {r x z i} (p : Path r x z i) : run x i=z := by
  induction p with
  | stop => rfl
  | step e _ ih => rw [shifted,(block e).2,ih]

theorem complete (x i : Nat) : Path i x (run x i) i := by
  induction i generalizing x with
  | zero => exact .stop x
  | succ i ih =>
    rw [Nat.add_comm,shifted]
    conv => arg 1; rw [Nat.add_comm]
    by_cases a : x%2=0
    · have e : 2^1*T x+1=3^0*(x+1) := by simp [T,a];omega
      simpa using Path.step e (ih (T x))
    · have e : 2^0*T x+1=3^1*(x/2+1) := by simp [T,a];omega
      have v : 2^1*(x/2+1)-1=x := by omega
      have w := Path.step e (ih (T x))
      rw [v] at w
      exact w

theorem two {b h s k j q} (e : Eqn b h s k j q) :
    Path 2 (2^h*q-1) b (h+s+(k+j)) := by
  obtain ⟨v,f,g⟩ := link e
  exact .step g (.step f (.stop b))

def nextBits (D : Nat) := (8*D+4)/5
def limit : Nat → Nat → Nat
 | 0,_ => 0
 | r+1,D => D+nextBits D+limit r (nextBits D)

theorem bound {r x z i} (p : Path r x z i) {D : Nat} (l : x<2^D) (u : 0<x) :
    i≤limit r D := by
  induction p generalizing D with
  | stop => exact Nat.zero_le _
  | @step r h j q b z i e _ ih =>
    have m := (block e).1
    have bpos := GateTest.pos _ (h+j) u
    rw [(block e).2] at bpos
    have qp : 0<q := by
      by_cases a : q=0
      · simp [a] at e
      omega
    have exp {v w : Nat} (g : 2^v≤2^w) : v≤w :=
      Nat.le_of_not_gt fun n => Nat.not_lt_of_ge g (Nat.lt_of_lt_of_le (show 2^w<2^(w+1) by rw [Nat.pow_succ];have := Nat.two_pow_pos w;omega) (Nat.pow_le_pow_right (by decide) n))
    have a : 2^h*q≤2^D := by omega
    have f := exp (Nat.le_trans (Nat.le_mul_of_pos_right _ qp) a)
    have t := Nat.le_trans (GuardRunWindow.power h q)
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left a 5))
    rw [← Nat.pow_mul,← Nat.pow_add] at t
    have g : 3^h*q≤2^(nextBits D) := by
      apply Nat.le_of_not_gt
      intro n
      have y := Nat.lt_of_lt_of_le (Nat.pow_lt_pow_left n (by decide : 5≠0)) t
      rw [← Nat.pow_mul] at y
      exact Nat.not_lt_of_ge (Nat.pow_le_pow_right (by decide)
        (by unfold nextBits;omega : 3*h+D*5≤nextBits D*5)) y
    have w := Nat.le_mul_of_pos_right (2^j) bpos
    have v := Nat.le_mul_of_pos_left b (Nat.two_pow_pos j)
    have c := exp (show 2^j≤2^(nextBits D) by omega)
    have := ih (by omega : b<2^(nextBits D)) bpos
    rw [limit];omega

#print axioms complete
#print axioms bound
end GuardRunBoundary

namespace GuardRunBoundary
open CrossScale Clock24 GateTest GuardSwitch StableEntry GuardTwoRuns

def Apart (a b : Nat) := ∀ i j, run a i ≠ run b j

theorem pull {a b t u r x i s y j} (d : Apart a b)
    (p : Path r x (run a t) i) (q : Path s y (run b u) j) : Apart x y := by
  intro m n g
  apply d (t+(m+j)) (u+(n+i))
  rw [shifted,shifted b,← sound p,← sound q,← shifted,← shifted,
    show i+(m+j)=m+(i+j) by omega,show j+(n+i)=n+(i+j) by omega,
    shifted,shifted y,g]

theorem splitAt {x y : Nat} (d : Apart x y) (v : Nat) :
    Apart x v ∨ Apart v y := by
  by_cases g : Apart x v
  · exact .inl g
  right
  intro i j h
  apply g
  intro m n e
  apply d (m+i) (j+n)
  rw [shifted,shifted y,e,← h,← shifted,← shifted,Nat.add_comm n]

theorem adjacent {x y : Nat} (d : Apart x y) (l : x≤y) :
    ∃ z, x≤z ∧ z<y ∧ Apart z (z+1) := by
  induction y with
  | zero => have a : x=0 := by omega
            exact False.elim (d 0 0 a)
  | succ y ih =>
    rcases splitAt d y with g|g
    · by_cases a : x≤y
      · obtain ⟨z,h,b,c⟩ := ih g a
        exact ⟨z,h,by omega,c⟩
      · exact False.elim (d 0 0 (show x=y+1 by omega))
    · exact ⟨y,by
        by_cases a : x=y+1
        · exact False.elim (d 0 0 a)
        omega,by omega,g⟩

theorem descent {a t u r x i s y j} (d : Apart a (a+1))
    (p : Path r x (run a t) i) (q : Path s y (run (a+1) u) j)
    (l : x≤y) (v : y≤a) :
    ∃ z, x≤z ∧ z<a ∧ Apart z (z+1) := by
  obtain ⟨z,h,b,c⟩ := adjacent (pull d p q) l
  exact ⟨z,h,by omega,c⟩

theorem inheritBad {a t r x i} (bad : ¬Converges a)
    (p : Path r x (run a t) i) : ¬Converges x := by
  intro c
  have h := (WordCover.reach x i).mp c
  rw [sound p] at h
  exact bad ((WordCover.reach a t).mpr h)

theorem earlier {a t r x i} (bad : ¬Converges a)
    (p : Path r x (run a t) i) (u : 0<x) (v : x<a) :
    ∃ z, 2^x.log2<z ∧ z≤x ∧ z<a ∧ x<2*z ∧ Converges (z-1) ∧ ¬Converges z := by
  have b := inheritBad bad p
  have g : Converges (2^x.log2) := ⟨x.log2,by simpa using PrimitiveRoots.halve x.log2 1⟩
  have l : 2^x.log2≤x := (Nat.le_log2 (by omega : x≠0)).mp (Nat.le_refl _)
  have ne : 2^x.log2≠x := fun e => b (e ▸ g)
  obtain ⟨z,⟨h,c⟩,m⟩ := FloorUnion.least (P:=fun z => 2^x.log2<z ∧ ¬Converges z)
    ⟨x,by omega,b⟩
  have w := m x ⟨by omega,b⟩
  have f := Nat.lt_log2_self (n:=x)
  rw [Nat.pow_succ] at f
  refine ⟨z,h,w,by omega,by omega,?_,c⟩
  by_cases e : z-1=2^x.log2
  · rw [e];exact g
  exact Classical.byContradiction fun n => by
    have := m (z-1) ⟨by omega,n⟩
    omega

#print axioms descent
#print axioms earlier
end GuardRunBoundary

namespace GuardRunBoundary
open CrossScale Clock24 GateTest GuardSwitch StableEntry

theorem leastBarrier {a : Nat} (d : Apart a (a+1))
    (m : ∀ z, 0<z → z<a → ¬Apart z (z+1))
    {t r x i} (p : Path r x (run (a+1) t) i) (u : 0<x) : a+1≤x := by
  by_cases h : a+1≤x
  · exact h
  have f : Path 0 a (run a 0) 0 := .stop a
  have g := pull d f p
  obtain ⟨z,l,b,c⟩ := adjacent (x:=x) (y:=a) (fun i j e => g j i e.symm) (by omega)
  exact False.elim (m z (by omega) b c)

theorem leastGuard {a : Nat} (d : Apart a (a+1))
    (m : ∀ z, 0<z → z<a → ¬Apart z (z+1)) : Guard (a+1) (a+1) := by
  intro t x i u e
  have p := complete x i
  rw [e] at p
  exact leastBarrier d m p (by omega)

theorem escape {a t r x i D n} (c : Check a n) (v : a≤2^D)
    (p : Path r x (run a t) i) (u : x%3≠0) (l : x<a) (w : t≤n) :
    n<limit r D := by
  have z := bound p (by omega : x<2^D) (by omega)
  exact Nat.lt_of_not_ge fun f => c x l u i (Nat.le_trans z f) t w (sound p)

#print axioms leastGuard
#print axioms escape
end GuardRunBoundary
