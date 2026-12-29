-- Lean 4.19 / 4.30-rc2. Local colour propagation in affine families.
import OrbitBirth
namespace IslandRules
open OrbitBirth GateTest CrossScale WordCover Classical

def Clean (y : Nat) := Island y ∧ y%8≠4 ∧ y%32≠5
def Reach (k : Nat) := ∃ a b, a≤32768 ∧ b<a ∧ Clean (a*k+b)
noncomputable def col (x n : Nat) : Nat := if (Converges n ↔ Converges x) then 0 else 1
noncomputable def ink (x k a b : Nat) := col x (a*k+b)
theorem same (x n m : Nat) : col x n=col x m ↔ (Converges n ↔ Converges m) := by
  by_cases a : Converges x <;> by_cases b : Converges n <;> by_cases c : Converges m <;>
    simp [col,a,b,c]

theorem even (x k a b : Nat) : ink x k (2*a) (2*b)=ink x k a b := by
  unfold ink
  rw [Nat.mul_assoc,← Nat.mul_add]
  exact (same _ _ _).mpr (OrbitAnchor.shift _ 1)

theorem odd (x k a b : Nat) : ink x k (2*a) (2*b+1)=ink x k (3*a) (3*b+2) := by
  apply (same _ _ _).mpr
  unfold Converges
  rw [reach _ 1]
  have h : run (2*a*k+(2*b+1)) 1=3*a*k+(3*b+2) := by
    rw [Nat.mul_assoc,Nat.mul_assoc 3];simp only [run,T];split <;> omega
  rw [h]

theorem seed (k b : Nat) (h : Island (288*k+b)) :
    let x := 288*k+b
    ink x k 288 b=0 ∧ ink x k 288 (b+1)=0 ∧ ink x k 576 (2*b+1)=1 := by
  unfold ink
  dsimp only
  rw [← Nat.add_assoc,show 576*k+(2*b+1)=2*(288*k+b)+1 by omega]
  simp [col,h.1.symm,show ¬(Converges (2*(288*k+b)+1) ↔ Converges (288*k+b))
    from fun e => h.2 e.symm]

theorem law (x k a b : Nat) (no : ¬Reach k)
    (ok : a≤32768 ∧ b<a ∧ a%32=0 ∧ b%8≠4 ∧ b%32≠5) :
    ink x k (2*a) (2*b+1)=ink x k a b ∨ ink x k (2*a) (2*b+1)=ink x k a (b+1) := by
  unfold ink
  rw [Nat.mul_assoc,← Nat.add_assoc (2*(a*k)),← Nat.mul_add,← Nat.add_assoc (a*k)]
  by_cases p : Converges (2*(a*k+b)+1) ↔ Converges (a*k+b)
  · exact .inl ((same _ _ _).mpr p)
  right
  apply (same _ _ _).mpr
  apply Classical.byContradiction
  intro q
  have e : Converges (a*k+b) ↔ Converges (a*k+b+1) := by
    by_cases z : Converges (2*(a*k+b)+1) <;> simp [z] at p q <;> simp [p,q]
  have w : 32∣a*k := Nat.dvd_mul_right_of_dvd (Nat.dvd_of_mod_eq_zero ok.2.2.1) _
  exact no ⟨a,b,ok.1,ok.2.1,⟨e,fun g => p g.symm⟩,by omega,by omega⟩

theorem mid {m l r i : Nat} (h : m=l ∨ m=r) (u : l=i) (v : r=i) : m=i := by omega
theorem left {m l r i j : Nat} (h : m=l ∨ m=r) (u : m=i) (v : r=j) (w : i≠j) : l=i := by omega
theorem right {m l r i j : Nat} (h : m=l ∨ m=r) (u : m=i) (v : l=j) (w : i≠j) : r=i := by omega
end IslandRules
