import FloorZeroOne

/-! A zero-one criterion for any invariant predicate on the positive integers. -/
namespace FloorInvariant
open Finset CrossScale Q3ShellCount FloorRoot FloorZeroOne
noncomputable section

def invariant (P : ℕ → Prop) := ∀ b, 0<b → (P b ↔ P (T b))

def num (P : ℕ → Prop) (h : ℕ) : ℕ := by
  classical
  exact ((box h).filter P).card

variable {P : ℕ → Prop}

theorem shift (a : invariant P) {x : ℕ} (p : 0<x) (j : ℕ) :
    P x ↔ P (run x j) := by
  induction j with
  | zero => rfl
  | succ j ih => exact ih.trans (a _ (GateTest.pos x j p))

theorem seed (a : invariant P) {x : ℕ} (p : 0<x) (b : P x) :
    ∃ y, y%2=1 ∧ y%3≠0 ∧ P y := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases e : x%2=0
    · apply ih (x/2) (by omega) (by omega)
      simpa [T,e] using (a _ p).mp b
    by_cases t : x%3=0
    · have r : run (4*x+1) 3 = T x :=
        (FloorAll.triple (k:=0) p (by omega)).1
      refine ⟨4*x+1,by omega,by omega,(shift a (by omega : 0<4*x+1) 3).mpr ?_⟩
      rw [r]
      exact (a _ p).mp b
    exact ⟨x,by omega,t,b⟩

theorem lower (a : invariant P) (b : ∃ x, 0<x ∧ P x) :
    ∃ c K : ℕ, ∀ h ≥ K, 2^h ≤ c*num P h := by
  classical
  obtain ⟨x,p,t⟩ := b
  obtain ⟨y,o,d,v⟩ := seed a p t
  obtain ⟨c,K,q⟩ := FloorRootDensity.shell y o d
  refine ⟨c,K,?_⟩
  intro h hh
  have u : 2^h ≤ c*PrimitiveRoots.tally (fun i => Hits y (2^h+i)) (2^h) :=
    q _ (hh.trans Nat.lt_two_pow_self.le)
  rw [tally_card (Hits y) h] at u
  apply u.trans
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro z hz
  obtain ⟨w,j,r⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨w,(shift a ((Nat.two_pow_pos _).trans_le (mem_Ico.mp w).1) j).mpr
    (by rw [r]; exact v)⟩

theorem criterion (a : invariant P) :
    (∀ C K : ℕ, ∃ h ≥ K, C*num P h*(2^h-num P h)<(2^h)^2) ↔
      (∀ x, 0<x → P x) ∨ (∀ x, 0<x → ¬P x) := by
  classical
  have comp (h : ℕ) : num (fun x => ¬P x) h = 2^h-num P h := by
    have u : num P h + num (fun x => ¬P x) h = 2^h :=
      (@card_filter_add_card_filter_not ℕ (box h) P (fun x => Classical.propDecidable (P x)) (fun x => Classical.propDecidable (¬P x))).trans (size h)
    omega
  constructor
  · intro s
    by_contra n
    push Not at n
    obtain ⟨c,K,u⟩ := lower a n.2
    obtain ⟨d,J,v⟩ := lower (P:=fun x => ¬P x) (fun z p => not_congr (a z p)) n.1
    obtain ⟨h,l,g⟩ := s (c*d) (K+J)
    have b := v h (by omega)
    rw [comp] at b
    rw [sq] at g
    exact g.not_ge ((Nat.mul_le_mul (u h (by omega)) b).trans (le_of_eq (by ring)))
  have z {Q : ℕ → Prop} (h : ℕ) (n : ∀ x, 0<x → ¬Q x) : num Q h = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨m,q⟩ := mem_filter.mp hx
    exact n x ((Nat.two_pow_pos _).trans_le (mem_Ico.mp m).1) q
  rintro (g|g) C K
  · refine ⟨K,le_rfl,?_⟩
    rw [←comp,z K (fun x p => not_not.mpr (g x p)),mul_zero]
    positivity
  refine ⟨K,le_rfl,?_⟩
  rw [z K g,mul_zero,zero_mul]
  positivity

#print axioms lower
#print axioms criterion
end
end FloorInvariant
