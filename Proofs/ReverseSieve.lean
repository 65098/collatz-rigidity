import Proofs.FutureFloor

namespace ReverseSieve
open FloorRoot FutureFloor CrossScale Clock24

structure Row where
  src : Nat
  depth : Nat
  residue : Nat
  odd : Nat

def modulus (r : Row) := 3^(r.odd+1)
def stride (r : Row) := 2^r.depth*3

def Valid (r : Row) : Prop :=
  r.src%3≠0 ∧ r.src<r.residue ∧ r.residue<modulus r ∧ stride r<modulus r ∧
  run r.src r.depth=r.residue ∧ odds r.src r.depth=r.odd

instance (r : Row) : Decidable (Valid r) := by unfold Valid;infer_instance

theorem lift (r : Row) (p : Valid r) (n : Nat) :
    run (r.src+stride r*n) r.depth=r.residue+modulus r*n ∧
    (r.src+stride r*n)%3 ≠ 0 := by
  obtain ⟨u,_,_,_,e,h⟩ := p
  unfold stride modulus
  rw [Nat.mul_assoc, (DeepFork.shadow r.src (3*n) r.depth).2,e,h,
    Nat.pow_succ, Nat.mul_assoc]
  refine ⟨rfl,?_⟩
  rw [← Nat.mul_assoc, Nat.mul_right_comm (2^r.depth) 3]
  omega

theorem futureBound {a x : Nat} (b : Barrier a x) (i : Nat) (r : Row)
    (p : Valid r) (e : run x i % modulus r=r.residue) :
    a ≤ r.src+stride r*(run x i / modulus r) := by
  obtain ⟨u,t⟩ := lift r p (run x i / modulus r)
  rw [← e,Nat.mod_add_div] at u
  exact (b i _ r.depth u).2 t

theorem exclude {a : Nat} (g : Minimum a) (r : Row) (p : Valid r) :
    a % modulus r ≠ r.residue := by
  intro e
  have u := futureBound (barrier g (by have := g.1;omega) g.2.2.1) 0 r p e
  rw [run] at u
  have h := Nat.mul_le_mul_right (a / modulus r) (Nat.le_of_lt p.2.2.2.1)
  have v := Nat.mod_add_div a (modulus r)
  have := p.2.1
  omega

def Allowed (l : List Row) (a : Nat) := ∀ r ∈ l, a % modulus r ≠ r.residue

theorem checkRows {a : Nat} (g : Minimum a) (l : List Row)
    (ok : l.all (fun r => decide (Valid r)) = true) : Allowed l a := by
  intro r h
  exact exclude g r (of_decide_eq_true (List.all_eq_true.mp ok r h))

end ReverseSieve
