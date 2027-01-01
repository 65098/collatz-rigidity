import GuardTreeTest
namespace TreeIntent
open CrossScale Clock24 GateTest GuardTreeTest GuardSwitch

theorem complete {a z n : Nat} (u : z%3≠0)
    (h : ∀ y<a, y%3≠0 → ∀ i≤n, run y i≠z) : tree a z n=true := by
  induction n generalizing z with
  | zero =>
    have l : a≤z := Nat.le_of_not_gt fun p => h z p u 0 (by decide) rfl
    simp [tree,l]
  | succ n ih =>
    have l : a≤z := Nat.le_of_not_gt fun p => h z p u 0 (by omega) rfl
    have back (w : Nat) (q : w%3≠0) (e : T w=z) : tree a w n=true := by
      apply ih q
      intro y b v i r p
      apply h y b v (i+1) (by omega)
      rw [run,p,e]
    rw [tree]
    split
    · rfl
    rw [Bool.and_eq_true,Bool.and_eq_true]
    refine ⟨⟨decide_eq_true l,back (2*z) (by omega) (by unfold T;split <;> omega)⟩,?_⟩
    split
    · exact back _ (by omega) (by unfold T; split <;> omega)
    · rfl

theorem exactScan {a n : Nat} (u : a%3≠0) : scan a n n=true ↔ Check a n := by
  refine ⟨verify a n,?_⟩
  intro c
  have row (t : Nat) (l : t≤n) : tree a (run a t) n=true :=
    complete (unit a t u) (fun y b v i r => c y b v i r t l)
  suffices ∀ t≤n, scan a n t=true from this n (Nat.le_refl _)
  intro t
  induction t with
  | zero => intro l;exact row 0 l
  | succ t ih =>
    intro l
    rw [scan, Bool.and_eq_true]
    exact ⟨ih (by omega),row _ l⟩

theorem nonunit : Check 6 1 ∧ scan 6 1 1=false := by
  refine ⟨?_,by decide⟩
  intro y b v i p t q
  rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;>
    rcases (show t=0 ∨ t=1 by omega) with rfl|rfl <;>
    simp only [run,T] <;> (try split)
  all_goals try split
  all_goals omega
#print axioms complete
#print axioms exactScan
#print axioms nonunit
end TreeIntent
