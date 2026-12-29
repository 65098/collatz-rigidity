import GuardTreeTest
import Proofs.GuardSparse

namespace GuardTreeComplete
open GuardTreeTest GuardSwitch GuardSparse GateTest CrossScale Clock24

/-- On unit targets the current node is itself an admissible source.
Both recursive calls, when taken, also have unit targets. -/
theorem treeIff {a z n : Nat} (u : z%3≠0) :
    tree a z n=true ↔ ∀ y<a, y%3≠0 → ∀ i≤n, run y i≠z := by
  refine ⟨fun b _ l p _ d => sound b l p d, ?_⟩
  induction n generalizing z with
  | zero =>
    intro h
    rw [tree,decide_eq_true_eq]
    exact Nat.le_of_not_gt fun l => h z l u 0 (Nat.le_refl _) rfl
  | succ n ih =>
    intro h
    have step (w : Nat) (v : w%3≠0) (e : T w=z) : tree a w n=true := by
      apply ih v
      intro y l p i d f
      exact h y l p (i+1) (by omega) (by rw [run,f,e])
    rw [tree]
    split
    · rfl
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    refine ⟨⟨Nat.le_of_not_gt fun l => h z l u 0 (by omega) rfl,
      step (2*z) (by omega) (by simp [T])⟩,?_⟩
    split
    · exact step _ (by omega) (by unfold T;split <;> omega)
    · rfl

theorem scanIff {a n : Nat} (u : a%3≠0) : scan a n n=true ↔ Check a n := by
  refine ⟨verify _ _,?_⟩
  intro h
  have each (t : Nat) (l : t≤n) : tree a (run a t) n=true :=
    (treeIff (unit a t u)).mpr fun y b v i d => h y b v i d t l
  have all (k : Nat) (p : k≤n) : scan a n k=true := by
    induction k with
    | zero => exact each 0 p
    | succ k ih => exact Bool.and_eq_true_iff.mpr ⟨ih (by omega),each _ p⟩
  exact all n (Nat.le_refl _)

theorem failure {a n : Nat} (u : a%3≠0) :
    scan a n n=false ↔ ∃ y, 0<y ∧ y<a ∧ y%3≠0 ∧ ∃ i≤n, ∃ t≤n, run y i=run a t := by
  constructor
  · intro f
    apply Classical.byContradiction
    intro no
    have g : Check a n := fun y l v i d t p e => no ⟨y,by omega,l,v,i,d,t,p,e⟩
    rw [(scanIff u).mpr g] at f
    contradiction
  · rintro ⟨y,_,l,v,i,d,t,p,e⟩
    cases b : scan a n n with
    | false => rfl
    | true => exact False.elim (verify a n b y l v i d t p e)

theorem criterion :
    (∀ x, 0<x → Converges x) ↔ ∀ a, Candidates a → ∃ n>a.log2, scan a n n=false := by
  rw [GuardSparse.criterion]
  have eq (a n : Nat) (s : Candidates a) : ¬Check a n ↔ scan a n n=false := by
    have v := s.1
    unfold GuardTwo.Four at v
    rw [← scanIff (a:=a) (by omega)]
    cases scan a n n <;> simp
  constructor
  · intro h a s
    obtain ⟨n,l,p⟩ := h a s
    exact ⟨n,l,(eq a n s).mp p⟩
  · intro h a s
    obtain ⟨n,l,p⟩ := h a s
    exact ⟨n,l,(eq a n s).mpr p⟩

end GuardTreeComplete
