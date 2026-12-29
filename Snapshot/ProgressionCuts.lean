import Std

/- Two finite facts used in §§9–10. They work for any deterministic map.
   The analytic uniformity and limiting statements are not formalized here. -/
namespace ProgressionCuts
variable (T : Nat → Nat)

def run (x : Nat) : Nat → Nat
  | 0 => x
  | i+1 => T (run x i)

theorem append (x i j : Nat) :
    run T x (i+j) = run T (run T x i) j := by
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg T ih

def First (B x t : Nat) : Prop :=
  run T x t ≤ B ∧ ∀ i < t, B < run T x i

theorem afterPrefix {B x t a : Nat} (h : First T B x t) (e : a ≤ t) :
    First T B (run T x a) (t-a) := by
  constructor
  · rw [← append, Nat.add_sub_of_le e]
    exact h.1
  · intro i hi
    rw [← append]
    exact h.2 _ (by omega)

theorem unique {B x s t : Nat} (h : First T B x s) (g : First T B x t) : s = t := by
  have a := h.1
  have b := g.1
  by_cases e : s < t
  · have := g.2 s e
    omega
  by_cases f : t < s
  · have := h.2 t f
    omega
  omega

-- s < a means the certificate actually traverses the edge out of the first landing.
theorem paidEdge {B x y s t a b : Nat}
    (h : First T B x s) (g : First T B y t)
    (meet : run T x a = run T y b) (diff : run T x s ≠ run T y t) :
    s < a ∨ t < b := by
  by_cases e : s < a
  · exact Or.inl e
  by_cases f : t < b
  · exact Or.inr f
  have u : a ≤ s := by omega
  have v : b ≤ t := by omega
  have i := afterPrefix T h u
  have j := afterPrefix T g v
  rw [meet] at i
  have eq := unique T i j
  have xs : run T x s = run T (run T x a) (s-a) := by
    rw [← append, Nat.add_sub_of_le u]
  apply False.elim
  apply diff
  rw [xs,meet,eq,← append,Nat.add_sub_of_le v]

def Meets (x z : Nat) : Prop := ∃ i j, run T x i = run T z j

theorem tailMeets {x z : Nat} (m : Meets T x z) (a : Nat) : Meets T (run T x a) z := by
  obtain ⟨i,j,h⟩ := m
  refine ⟨i,j+a,?_⟩
  rw [← append,Nat.add_comm a i,append,append T z j a,h]

-- The cutoff J is uniform over all starting values that meet z and visit [0,R].
theorem movingRoot (z R : Nat) :
    ∃ J, ∀ j ≥ J, ∀ x, Meets T x z → ∀ a, run T x a ≤ R →
      ∃ t, run T x t = run T z j := by
  have base : ∀ B : Nat, ∃ J, ∀ u ≤ B, Meets T u z →
      ∃ i k, k ≤ J ∧ run T u i = run T z k := by
    intro B
    induction B with
    | zero =>
      by_cases m : Meets T 0 z
      · obtain ⟨i,k,h⟩ := m
        refine ⟨k,?_⟩
        intro u hu _
        have : u = 0 := by omega
        subst u
        exact ⟨i,k,Nat.le_refl _,h⟩
      · refine ⟨0,?_⟩
        intro u hu g
        have : u = 0 := by omega
        subst u
        exact False.elim (m g)
    | succ B ih =>
      obtain ⟨J,h⟩ := ih
      by_cases m : Meets T (B+1) z
      · obtain ⟨i,k,e⟩ := m
        refine ⟨max J k,?_⟩
        intro u hu g
        by_cases a : u ≤ B
        · obtain ⟨v,w,b,c⟩ := h u a g
          exact ⟨v,w,by omega,c⟩
        · have : u = B+1 := by omega
          subst u
          exact ⟨i,k,by omega,e⟩
      · refine ⟨J,?_⟩
        intro u hu g
        by_cases a : u ≤ B
        · exact h u a g
        · have : u = B+1 := by omega
          subst u
          exact False.elim (m g)
  obtain ⟨J,h⟩ := base R
  refine ⟨J,?_⟩
  intro j hj x m a ha
  obtain ⟨i,k,hk,e⟩ := h _ ha (tailMeets T m a)
  refine ⟨a+i+(j-k),?_⟩
  rw [append,append T x a i,e,← append,Nat.add_sub_of_le (show k ≤ j by omega)]

#print axioms paidEdge
#print axioms movingRoot
end ProgressionCuts
