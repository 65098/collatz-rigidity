-- Lean 4.19 / 4.30-rc2. Uniform two-ascent arithmetic test.
import GuardSegment
import SummitFlex
import RiseClock
namespace GuardTwoRuns
open CrossScale Clock24 GuardSwitch StableEntry GuardTreeTest GuardSegment

-- h odd, s even, k odd, j even steps in chronological order.
def Eqn (b h s k j q : Nat) :=
  2^(k+s)*(2^j*b+1)=3^k*(2^s-1)+3^(k+h)*q
instance (b h s k j q : Nat) : Decidable (Eqn b h s k j q) := by
  unfold Eqn;infer_instance

theorem link {b h s k j q : Nat} (g : Eqn b h s k j q) :
    ∃ v, 2^j*b+1=3^k*v ∧ 2^s*(2^k*v-1)+1=3^h*q := by
  unfold Eqn at g
  rw [Nat.pow_add 3 k,Nat.mul_assoc (3^k),← Nat.mul_add] at g
  obtain ⟨v,e⟩ := SummitFlex.cancel k (2^j*b+1) (k+s) ⟨_,g⟩
  rw [e,Nat.mul_left_comm] at g
  have z := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0<3) (n:=k)) g
  have p : 0<v := by
    by_cases w : v=0
    · rw [w] at e;simp at e
    omega
  have t := Nat.mul_pos (Nat.two_pow_pos k) p
  have m := Nat.le_mul_of_pos_right (2^s) t
  have := Nat.two_pow_pos s
  refine ⟨v,e,?_⟩
  rw [Nat.pow_add,Nat.mul_comm (2^k),Nat.mul_assoc] at z
  rw [Nat.mul_sub,Nat.mul_one];omega

theorem block {b k j v : Nat} (g : 2^j*b+1=3^k*v) :
    2^k*v-1+1=2^k*v ∧ run (2^k*v-1) (k+j)=b := by
  have p : 0<v := by
    by_cases w : v=0
    · rw [w] at g;simp at g
    omega
  have t := Nat.mul_pos (Nat.two_pow_pos k) p
  have e : 2^k*v-1+1=2^k*v := by omega
  have u := RiseClock.climb e
  exact ⟨e,by rw [shifted,show run (2^k*v-1) k=2^j*b by omega,PrimitiveRoots.halve]⟩

theorem route {b h s k j q : Nat} (g : Eqn b h s k j q) :
    run (2^h*q-1) (h+s+(k+j))=b := by
  obtain ⟨v,r,t⟩ := link g
  rw [shifted,(block t).2,(block r).2]

theorem reject {a t h s k j q : Nat} (g : Eqn (run a t) h s k j q)
    (l : 2^h*q≤a) (u : (2^h*q-1)%3≠0) :
    ¬Check a (max t (h+s+(k+j))) := by
  intro c
  exact c _ (by omega : 2^h*q-1<a) u _ (Nat.le_max_right _ _) _ (Nat.le_max_left _ _) (route g)

theorem cost {a t h s k j q : Nat} (g : Eqn (run a t) h s k j q)
    (u : (2^h*q-1)%3≠0) (p : Guard a a) :
    3^(k+h)*(a+1)+2^h*(3^k*(2^s-1)) ≤ 2^(h+(k+s))*(2^j*run a t+1) := by
  have f := p t _ _ u (route g)
  have z : a+1≤2^h*q := by omega
  rw [Nat.pow_add 2 h,Nat.mul_assoc,g,Nat.mul_add (2^h),Nat.add_comm,
    Nat.mul_left_comm (2^h) (3^(k+h))]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ z) _

def Separates (a d : Nat) :=
  Check a a.log2 ∧ Check a (d-1) ∧ ¬Check a d ∧ ∀ t≤d, Clear a (run a t)

theorem cert (a n t h s k j q d : Nat) (v : a<2^(n+1)) (l : n<d)
    (e : d=max t (h+s+(k+j))) (w : Eqn (run a t) h s k j q)
    (b : 2^h*q≤a) (u : (2^h*q-1)%3≠0)
    (f : scan a (d-1) (d-1)=true) (p : screen a n d=true) : Separates a d := by
  have r := verify _ _ f
  have m : a.log2≤d-1 := by
    by_cases z : a=0
    · rw [z,Nat.log2_zero];omega
    have := (Nat.log2_lt z).mpr v;omega
  exact ⟨fun y g o i x t z => r y g o i (Nat.le_trans x m) t (Nat.le_trans z m),
    r,by rw [e];exact reject w b u,screened v p⟩
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
theorem row23 : 25727%36=23 ∧ Separates 25727 15 :=
  ⟨by decide,cert 25727 14 9 3 1 9 2 2541 15 (by decide) (by decide) rfl
    (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)⟩
theorem row7 : 121471%36=7 ∧ Separates 121471 18 :=
  ⟨by decide,cert 121471 16 18 3 1 4 2 14413 18 (by decide) (by decide) rfl
    (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)⟩
theorem row19 : 183295%36=19 ∧ Separates 183295 18 :=
  ⟨by decide,cert 183295 17 18 8 3 3 2 537 18 (by decide) (by decide) rfl
    (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)⟩
theorem row31 : 473179%36=31 ∧ Separates 473179 27 :=
  ⟨by decide,cert 473179 18 27 3 1 5 2 53293 27 (by decide) (by decide) rfl
    (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)⟩
#print axioms route
#print axioms cost
#print axioms row23
#print axioms row7
#print axioms row19
#print axioms row31
end GuardTwoRuns
