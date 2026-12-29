-- Lean 4.19.0 and 4.30.0-rc2. Uses StableBasin, ForkCollision, FloorRoot.
import StableBasin
import ForkCollision
namespace StableEntry
open StableBasin PrimitiveRoots ForwardFloors CrossScale Clock24 GateTest FloorRoot
open FloorUnion Classical OddCharge FoldShell WordCover

def Floor (a z : Nat) := Hits z a ∧ ∀ u i, u%3≠0 → run u i=z → a≤u
def First (a x n : Nat) := Floor a (run x n) ∧ ∀ t<n, ¬Floor a (run x t)
def Guard (a x : Nat) := ∀ t y i, y%3≠0 → run y i=run x t → a≤y

theorem protect {a x : Nat} (m : Minimum a) (e : Hits a x) : Guard a x := by
  intro t y i u f
  apply m.2.2.2 y (by omega) u
  intro c
  have p := (reach y i).mp c
  rw [f] at p
  obtain ⟨r,g⟩ := e
  have q := (reach x r).mp ((reach x t).mpr p)
  rw [g] at q
  exact m.2.2.1 q

theorem stable {a x n : Nat} (g : Guard a x) (h : Floor a (run x n))
    (j : Nat) (l : n≤j) : Floor a (run x j) := by
  obtain ⟨t,e⟩ := h.1
  exact ⟨⟨t+(j-n),by rw [shifted,e,← shifted,Nat.add_sub_of_le l]⟩,g j⟩

theorem beginAt {a x : Nat} (g : Guard a x) (h : Hits a x) : ∃ n, First a x n := by
  obtain ⟨r,e⟩ := h
  have s : Floor a (run x r) := ⟨⟨0,by rw [run,e]⟩,g r⟩
  obtain ⟨n,p,b⟩ := least (P:=fun t => Floor a (run x t)) ⟨r,s⟩
  exact ⟨n,p,fun t l u => Nat.not_le_of_gt l (b t u)⟩

theorem late {a x n B m : Nat} (g : Guard a x) (f : Falling B m x)
    (h : Floor a (run x n)) : m≤n := by
  apply Nat.le_of_not_lt
  intro l
  obtain ⟨t,e⟩ := h.1
  obtain ⟨u,p,q,i,w⟩ := f n l a t e _ (Nat.le_refl _)
  exact Nat.not_lt_of_ge (g _ u i p w) q

-- Any non-initial entry on the root orbit has two distinct unit parents.
theorem fork {a x n z : Nat} (g : Guard a x) (aa : a%3≠0) (xx : x%3≠0)
    (h : First a x (n+1)) (p : run x (n+1)=z) (v : Nat) (u : Hits v a)
    (e : T v=z) : 3*a+1≤2*z ∧ (z%9=2 ∨ z%9=8) := by
  obtain ⟨j,b⟩ := u
  have w : v%3≠0 := b ▸ GateTest.unit a j aa
  have y := GateTest.unit x n xx
  have d : v≠run x n := by
    intro c
    exact h.2 n (by omega) ⟨⟨j,b.trans c⟩,g n⟩
  have l := g (n+1) v 1 w (by rw [p];exact e)
  have r := g n _ 0 y rfl
  rcases ForkCollision.twoArms e (show T (run x n)=z from p) d with b|b
  · exact ⟨by omega,(ForkCollision.unitArms b.2.2.1).mp w⟩
  · exact ⟨by omega,(ForkCollision.unitArms b.2.2.1).mp y⟩

theorem low {a x n : Nat} (g : Guard a x) (aa : a%3≠0) (xx : x%3≠0)
    (h : First a x (n+1)) (b : 2*run x (n+1)≤3*a) :
    run x (n+1)=a ∧ run x n=2*a ∧ ∀ j, 0<j → run a j≠a := by
  have only (j : Nat) (e : run a j=run x (n+1)) : j=0 := by
    cases j with
    | zero => rfl
    | succ j =>
      have f := (fork g aa xx h rfl (run a j) ⟨j,rfl⟩ e).1
      omega
  obtain ⟨j,e⟩ := h.1.1
  rw [only j e,run] at e
  have y := g n _ 0 (GateTest.unit x n xx) rfl
  refine ⟨e.symm,?_,fun k l p => Nat.ne_of_gt l (only k (p.trans e))⟩
  rw [run] at e
  unfold T at e
  split at e <;> omega

theorem entry {a x : Nat} (g : Guard a x) (aa : a%3≠0) (p : Base a x)
    (b : a<x) : ∃ n, First a x (n+1) ∧
      ((run x (n+1)=a ∧ run x n=2*a ∧ ∀ j, 0<j → run a j≠a) ∨
       (3*a+1≤2*run x (n+1) ∧ (run x (n+1)%9=2 ∨ run x (n+1)%9=8))) := by
  obtain ⟨n,h⟩ := beginAt g p.1
  cases n with
  | zero =>
    obtain ⟨t,e⟩ := h.1.1
    exact False.elim (Nat.not_le_of_gt b (p.2.2 _ _ aa e))
  | succ n =>
    refine ⟨n,h,?_⟩
    by_cases l : 2*run x (n+1)≤3*a
    · exact .inl (low g aa p.2.1 h l)
    obtain ⟨j,e⟩ := h.1.1
    cases j with
    | zero => rw [run] at e;omega
    | succ j => exact .inr (fork g aa p.2.1 h rfl (run a j) ⟨j,rfl⟩ e)
#print axioms entry
#print axioms late
end StableEntry

namespace StableEntry
open StableBasin PrimitiveRoots CrossScale Clock24 GateTest FloorRoot
-- For a basin point, high first stabilization forces an actual return.
theorem returns {a x n : Nat} (g : Guard a x) (hit : Hits a x)
    (h : First a x n) (ne : run x n≠a) : ∃ j, 0<j ∧ run a j=a := by
  obtain ⟨r,p⟩ := hit
  have l : n≤r := Nat.le_of_not_lt fun e =>
    h.2 r e ⟨⟨0,by rw [run,p]⟩,g r⟩
  obtain ⟨t,q⟩ := h.1.1
  have b : 0<t := Nat.pos_of_ne_zero fun w => by rw [w,run] at q;exact ne q.symm
  exact ⟨t+(r-n),by omega,by rw [shifted,q,← shifted,Nat.add_sub_of_le l,p]⟩
#print axioms returns
#print axioms protect
end StableEntry
