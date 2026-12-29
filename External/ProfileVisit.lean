import FloorCanonical
import Q3ShellOdd

/-! A uniform-in-time comparison of visits from odd members of one class. -/
namespace ProfileVisit
open FloorCanonical Q1Retention CrossScale Clock24 Finset
noncomputable section
variable {x y : ℕ} {f : ℕ → ℝ}

def visit (f : ℕ → ℝ) (n x : ℕ) := ∑ j ∈ range n, f (S^[j] x)

theorem odd (p : 0<x) : least x % 2=1 := by
  obtain ⟨v,t,m⟩ := spec p
  by_contra h
  have w : run (least x) 1 = least x / 2 := by
    simp [run,T,show least x%2=0 by omega]
  have g := m _ (show 0<least x/2 by omega)
    (FloorCanonical.trans t ⟨1,0,w⟩)
  omega

theorem project (a : x%2=1) (b : y%2=1) (e : FloorMeet.meet x y) :
    ∃ i j : ℕ, S^[i] x = S^[j] y := by
  obtain ⟨k,l,t⟩ := e
  refine ⟨odds x k,odds y l,?_⟩
  have v := congrArg oddPart t
  rwa [Q3ShellOdd.project,Q3ShellOdd.project,od _ a,od _ b] at v

theorem bound (h : ∀ z, |f z| ≤ 1) (n x : ℕ) : |visit f n x| ≤ n := by
  unfold visit
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun j _ => h (S^[j] x))).trans (by simp))

theorem add (f : ℕ → ℝ) (n m x : ℕ) :
    visit f (n+m) x = visit f n x + visit f m (S^[n] x) := by
  unfold visit
  rw [sum_range_add]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [Nat.add_comm,Function.iterate_add_apply]

theorem shift (h : ∀ z, |f z| ≤ 1) (n x i : ℕ) :
    |visit f n x - visit f n (S^[i] x)| ≤ (2:ℝ)*i := by
  have e := add f n i x
  rw [Nat.add_comm,add] at e
  rw [show visit f n x - visit f n (S^[i] x) =
    visit f i x - visit f i (S^[n] x) by linarith only [e]]
  exact (abs_sub _ _).trans (by linarith only [bound h i x,bound h i (S^[n] x)])

theorem compare (h : ∀ z, |f z| ≤ 1) (n : ℕ) {i j : ℕ} (e : S^[i] x = S^[j] y) :
    |visit f n x - visit f n y| ≤ ((2*(i+j):ℕ):ℝ) := by
  have a := shift h n x i
  rw [e] at a
  have b := shift h n y j
  rw [abs_sub_comm] at b
  apply (abs_sub_le _ (visit f n (S^[j] y)) _).trans
  push_cast
  linarith only [a,b]

theorem replace : ∃ g : ℕ → ℕ, ∀ x : ℕ, x%2=1 → ∀ n : ℕ, ∀ f : ℕ → ℝ,
    (∀ z, |f z| ≤ 1) → |visit f n x - visit f n (least x)| ≤ g x := by
  have w (x : ℕ) (a : x%2=1) : ∃ i j : ℕ, S^[i] x = S^[j] (least x) :=
    project a (odd (by omega)) (spec (by omega)).2.1
  choose! i j t using w
  exact ⟨fun x => 2*(i x+j x),fun x a n _ h => compare h n (t x a)⟩

#print axioms odd
#print axioms bound
#print axioms replace
end
end ProfileVisit
