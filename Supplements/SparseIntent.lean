import Density
import GuardRunTriple
namespace SparseIntent
open GateTest FoldShell CollatzResearch PrimitiveRoots GuardRunTriple WordCover
theorem sparse :
    (∀ A L : ℕ, ∃ N d, L<N ∧ A*MultiCover.tail N d N N < N) ↔
    ∀ x, 0<x → Converges x := by
  refine ⟨CollatzDensity.convergenceFromSparse,?_⟩
  intro g
  apply sparseIff.mpr
  intro A L
  have z : (fun i => live (L+1+i)) = fun _ => 0 := by
    funext i
    exact if_pos (g _ (by omega))
  refine ⟨L+1,by omega,?_⟩
  unfold FoldShell.sum
  rw [z, Competition.empty, Nat.mul_zero]
  omega

theorem noHard (g : ∀ x, 0<x → Converges x) (M : ℕ → ℕ) (Z : ℕ → ℕ → ℕ) (h : ℕ) :
    GuardRunTriple.count M Z h = 0 := by
  have f : ∀ t, ¬Hard M Z h t := by
    intro t w
    have q := w.1.1.1.1.1.1.1
    have p := (Nat.two_pow_pos _).trans_le q.1
    exact q.2.2 ⟨fun _ => g _ (Nat.succ_pos _),fun _ => g t p⟩
  unfold GuardRunTriple.count tally
  simp [bit, f, Competition.empty]

theorem fixedRate (M : ℕ → ℕ) (Z : ℕ → ℕ → ℕ) (room : ∀ h, M h≤2^(h/4))
    (C H : ℕ) :
    (∀ h≥H, h^2*GuardRunTriple.count M Z h≤C*2^h) ↔ ∀ x, 0<x → Converges x := by
  refine ⟨finish M Z room C H,?_⟩
  intro g h _
  rw [noHard g,Nat.mul_zero]
  exact Nat.zero_le _
#print axioms sparse
#print axioms noHard
#print axioms fixedRate
end SparseIntent
