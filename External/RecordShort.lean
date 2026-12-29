import Q1SparseRun

/-! A bounded inverse slope on a short shortcut segment limits the
diameter of every fibre with fixed endpoint, length and odd count. -/
namespace RecordShort
open CrossScale Clock24 Finset

def bounded (z r A : ℕ) := ∀ i ≤ r, 2^i ≤ A*3^(odds z i)

theorem tight {z r A : ℕ} (h : bounded z r A) :
    z*3^(odds z r) ≤ 2^r*run z r ∧
    3*(2^r*run z r) ≤ (3*z+odds z r*A)*3^(odds z r) := by
  induction r with
  | zero => simp [odds,run]
  | succ r ih =>
    obtain ⟨l,u⟩ := ih (fun i hi => h i (by omega))
    rw [odds,run,pow_succ,mul_assoc]
    by_cases a : run z r%2=0
    · have e : 2*T (run z r) = run z r := by unfold T; split <;> omega
      rw [a,Nat.add_zero,e]
      exact ⟨l,u⟩
    have e : 2*T (run z r) = 3*run z r+1 := by unfold T; split <;> omega
    rw [show run z r%2=1 by omega,e,pow_succ]
    constructor
    · nlinarith only [l,Nat.zero_le (2^r)]
    · nlinarith only [u,h r (Nat.le_succ r)]

theorem length (z r : ℕ) : odds z r ≤ r := by
  induction r with
  | zero => exact le_rfl
  | succ r ih => rw [odds]; omega

theorem bound {z r A : ℕ} (h : bounded z r A) :
    z*3^(odds z r) ≤ 2^r*run z r ∧ 2^r*run z r ≤ (z+r*A)*3^(odds z r) := by
  obtain ⟨l,u⟩ := tight h
  refine ⟨l,?_⟩
  have a := Nat.mul_le_mul_right (3^(odds z r)) (Nat.mul_le_mul_right A (length z r))
  nlinarith only [a,u,Nat.zero_le (r*A*3^(odds z r))]

theorem diameter {z t r A : ℕ} (a : bounded z r A) (b : bounded t r A)
    (e : run z r = run t r) (d : odds z r = odds t r) :
    z ≤ t + odds t r*A/3 := by
  have l := (tight a).1
  rw [e,d] at l
  have u := (Nat.mul_le_mul_left 3 l).trans (tight b).2
  rw [←mul_assoc] at u
  have := Nat.le_of_mul_le_mul_right u (by positivity)
  omega

theorem fiber {U : Finset ℕ} {r q y A : ℕ}
    (h : ∀ z ∈ U, bounded z r A ∧ odds z r=q ∧ run z r=y) :
    U.card ≤ q*A/3+1 := by
  rcases U.eq_empty_or_nonempty with e|u
  · simp [e]
  let t := U.min' u
  obtain ⟨a,b,c⟩ := h t (min'_mem _ _)
  have sub : U ⊆ Icc t (t+q*A/3) := by
    intro z hz
    obtain ⟨l,m,n⟩ := h z hz
    have d := diameter l a (n.trans c.symm) (m.trans b.symm)
    rw [b] at d
    exact mem_Icc.mpr ⟨min'_le _ _ hz,d⟩
  apply (card_le_card sub).trans
  rw [Nat.card_Icc]
  omega

theorem count {U : Finset ℕ} {r q y A L : ℕ} (p : r ≤ L)
    (h : ∀ z ∈ U, bounded z r A ∧ odds z r=q ∧ run z r=y) :
    U.card ≤ L*A+1 := by
  rcases U.eq_empty_or_nonempty with e|⟨z,hz⟩
  · simp [e]
  have l := length z r
  rw [(h z hz).2.1] at l
  apply (fiber h).trans
  have := Nat.mul_le_mul_right A (l.trans p)
  omega

#print axioms tight
#print axioms bound
#print axioms fiber
#print axioms count
end RecordShort
