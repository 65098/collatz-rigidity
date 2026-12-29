-- Lean 4.30.0-rc2. Harmonic transfer back to the same sources and signed correction control.
import GuardMatchClock
import IslandPortMean
namespace GuardMatchSync
open GuardMatchClock GuardMatchLines GuardMatchDepth GuardMatchHarmonic StripLines
open CrossScale Clock24 IslandRestart IslandPortAverage IslandPortPhase GateTest Filter Classical
noncomputable section

def skew (x D I J : ℕ) := err (x+1) D J-err x D I

def Origin (j : ℕ) (r : ℕ × ℕ) (t : Tag) (a : ℝ) (I J A B x : ℕ) :=
  At j r t a I J (run x I) x (run (x+1) J) ∧ odds x I=A ∧ odds (x+1) J=B

theorem thin {j I J A B x X : ℕ} {r : ℕ × ℕ} {t : Tag} {a : ℝ}
    (u : Origin j r t a I J A B x) (v : Origin j r t a I J A B X) :
    |skew x (depth j r) I J-skew X (depth j r) I J|<2 := by
  obtain ⟨⟨_,_,_,_,_,q,_,_,_,e,_,_,l,_⟩,_,b⟩ := u
  obtain ⟨⟨_,_,_,_,_,_,_,_,_,E,_,_,L,_⟩,_,c⟩ := v
  have s := IslandPortMean.intercept x (depth j r) I J
  have g := IslandPortMean.intercept X (depth j r) I J
  have m : scale (depth j r) (X+1) J=scale (depth j r) (x+1) J := by unfold scale;rw [b,c]
  rw [← e] at s
  rw [← E,m] at g
  obtain ⟨o,p⟩ := l
  obtain ⟨O,P⟩ := L
  dsimp only at o p O P
  rw [abs_lt]
  have y := (IslandPortPhase.size q).1
  constructor
  · apply lt_of_mul_lt_mul_left _ (by linarith : 0≤scale (depth j r) (x+1) J)
    unfold skew;linarith
  apply lt_of_mul_lt_mul_left _ (by linarith : 0≤scale (depth j r) (x+1) J)
  unfold skew;linarith

theorem push {j I J A B : ℕ} {r : ℕ × ℕ} {t : Tag} {a : ℝ} {Y : Finset ℕ}
    (u : ∀ y∈Y, Exact j r t a I J A B y) :
    ∃ X : Finset ℕ, (∀ x∈X, Origin j r t a I J A B x) ∧
      Set.InjOn (fun x => run x I) (X : Set ℕ) ∧ weight Y ≤ 2^(depth j r+1)*weight X := by
  have f (y : ℕ) : ∃ x, y∈Y → Origin j r t a I J A B x ∧ run x I=y := by
    by_cases e : y∈Y
    · obtain ⟨x,z,p,l⟩ := u y e
      have k : run x I=y ∧ run (x+1) J=z := by
        obtain ⟨_,_,_,_,_,_,d,q,_⟩ := p
        exact ⟨d,q⟩
      refine ⟨x,fun _ => ⟨⟨?_,l⟩,k.1⟩⟩
      rwa [k.1,k.2]
    exact ⟨0,fun y => (e y).elim⟩
  choose F w using f
  refine ⟨Y.image F,?_,?_,?_⟩
  · intro x m
    obtain ⟨y,g,rfl⟩ := Finset.mem_image.mp m
    exact (w y g).1
  · intro x m z b e
    obtain ⟨y,g,rfl⟩ := Finset.mem_image.mp m
    obtain ⟨Y,G,rfl⟩ := Finset.mem_image.mp b
    exact congrArg F ((w y g).2.symm.trans (e.trans (w Y G).2))
  have inj : Set.InjOn F (Y : Set ℕ) := by
    intro y b z d e
    exact (w y b).2.symm.trans ((congrArg (fun x => run x I) e).trans (w z d).2)
  unfold weight
  rw [Finset.sum_image inj,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro y b
  obtain ⟨⟨⟨i,_,_,k,v,_⟩,_⟩,e⟩ := w y b
  have p : 0<F y := (Nat.two_pow_pos _).trans_le k.1.1.1
  have z : 0<y := e ▸ GateTest.pos _ I p
  have l := (OddCharge.ordered (F y) I).trans (Nat.mul_le_mul_right _ (IslandLadder.before v))
  have q : F y≤2^(depth j r+1)*y := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by decide : 0<3) (n:=odds (F y) I))
    rw [e] at l
    exact l.trans_eq (by rw [pow_succ];ring)
  rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by exact_mod_cast z) (by exact_mod_cast p),one_mul]
  exact_mod_cast q

theorem forced (bad : ∃ x, 0<x ∧ ¬Converges x) (b : ℕ → ℝ) (s : Summable b) :
    ∃ᶠ j in atTop, ∃ r∈pool, ∃ t∈palette (last j), ∃ a : ℝ, 1/2≤a ∧ a≤2 ∧
      ∃ I J A B, ∃ X : Finset ℕ, (∀ x∈X, Origin j r t a I J A B x) ∧
      Set.InjOn (fun x => run x I) (X : Set ℕ) ∧
      (∀ x∈X, ∀ y∈X, |skew x (depth j r) I J-skew y (depth j r) I J|<2) ∧
      b j < GuardMatchClock.factor j*(2^(depth j r+1)*weight X) := by
  apply (GuardMatchClock.forced bad b s).mono
  rintro j ⟨r,p,t,m,a,q,v,I,J,A,B,Y,g,u⟩
  obtain ⟨X,z,l,w⟩ := push g
  exact ⟨r,p,t,m,a,q,v,I,J,A,B,X,z,l,fun x f y e => thin (z x f) (z y e),
    u.trans_le (mul_le_mul_of_nonneg_left w (by unfold GuardMatchClock.factor;positivity))⟩
#print axioms thin
#print axioms push
#print axioms forced
end
end GuardMatchSync
