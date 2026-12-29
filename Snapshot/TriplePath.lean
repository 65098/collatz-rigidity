import BoundaryDescent
namespace TriplePath
abbrev P := Nat × Nat
def val (p : P) (k : Nat) := p.1*k+p.2

def step (p q : P) : Prop :=
  (q.1 = 2*p.1 ∧ q.2 = 2*p.2) ∨
  (2*q.1 = 3*p.1 ∧ 2*q.2 = 3*p.2+1) ∨
  (q.1 = 3*p.1 ∧ q.2 = 3*p.2 ∧ p.1%8 = 0 ∧ p.2%8 = 1)
instance (p q : P) : Decidable (step p q) := by unfold step; infer_instance

def path (p z : P) : List P → Prop
  | [] => p = z
  | q::rest => (step p q ∨ step q p) ∧ path q z rest

noncomputable instance pathDec (p z : P) (l : List P) : Decidable (path p z l) := by
  induction l generalizing p with
  | nil => simp only [path]; infer_instance
  | cons q l ih =>
    rw [path]
    letI := ih q
    infer_instance

variable {α : Type} (f : Nat → α)
    (even : ∀ n, f (2*n) = f n)
    (odd : ∀ n, f (2*n+1) = f (3*n+2))
    (test : ∀ k, f (8*k+1) = f (3*(8*k+1)))
include even odd test in
theorem sound (p q : P) (h : step p q) (k : Nat) : f (val p k) = f (val q k) := by
  rcases h with ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b,c,d⟩
  · rw [show val q k = 2*val p k by unfold val; rw [a,b,Nat.mul_assoc]; omega, even]
  · have aux : 2*val q k = 3*val p k+1 := by
      unfold val
      rw [Nat.mul_add, ← Nat.mul_assoc, a, b, Nat.mul_assoc]
      omega
    have s := odd (val p k / 2)
    rw [show 2*(val p k/2)+1 = val p k by omega,
        show 3*(val p k/2)+2 = val q k by omega] at s
    exact s
  · have m : val p k % 8 = 1 := by
      unfold val
      rw [Nat.add_mod, Nat.mul_mod, c,d]
      simp
    have s := test (val p k/8)
    rw [show 8*(val p k/8)+1 = val p k by omega] at s
    rw [show val q k = 3*val p k by unfold val; rw [a,b,Nat.mul_assoc]; omega]
    exact s

def claim (x y : Nat) := ∀ k : Nat, f (x*k+y) = f (3*(x*k+y))

include even odd test in
theorem certify (x y : Nat) (l : List P)
    (h : path (x,y) (3*x,3*y) l) : claim f x y := by
  intro k
  have aux (p z : P) (r : List P) (ok : path p z r) : f (val p k) = f (val z k) := by
    induction r generalizing p with
    | nil => rw [path] at ok; rw [ok]
    | cons q r ih =>
      rw [path] at ok
      refine Eq.trans ?_ (ih q ok.2)
      rcases ok.1 with h1 | h1
      · exact sound f even odd test p q h1 k
      · exact (sound f even odd test q p h1 k).symm
  have e := aux _ _ _ h
  simp only [val, Nat.mul_assoc] at e
  rw [Nat.mul_add]
  exact e

theorem split2 (x y : Nat) (a : claim f (x*2) y) (b : claim f (x*2) (y+x)) :
    claim f x y := by
  intro k
  have h : k = 2*(k/2) ∨ k = 2*(k/2)+1 := by omega
  rcases h with h|h
  · rw [h, ← Nat.mul_assoc]; exact a _
  · rw [h, Nat.mul_add, ← Nat.mul_assoc, Nat.mul_one, Nat.add_assoc,Nat.add_comm x y]
    exact b _

theorem split3 (x y : Nat) (a : claim f (x*3) y) (b : claim f (x*3) (y+x))
    (c : claim f (x*3) (y+x*2)) : claim f x y := by
  intro k
  have h : k = 3*(k/3) ∨ k = 3*(k/3)+1 ∨ k = 3*(k/3)+2 := by omega
  rcases h with h|h|h
  · rw [h, ← Nat.mul_assoc]; exact a _
  · rw [h, Nat.mul_add, ← Nat.mul_assoc, Nat.mul_one, Nat.add_assoc,Nat.add_comm x y]
    exact b _
  · rw [h, Nat.mul_add, ← Nat.mul_assoc, Nat.add_assoc,Nat.add_comm (x*2) y]
    exact c _
end TriplePath
