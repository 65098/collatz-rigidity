-- Lean 4.19 / 4.30-rc2. Imports the main project's GuardMersenne and GuardRepeat.
import GuardSummit
import Proofs.GuardMersenne
import Proofs.GuardRepeat
import Proofs.GuardSparse
import PairTrace
namespace SummitConflict
open GuardSummit GuardSwitch GuardSparse CrossScale Clock24 FloorRoot StableEntry

def BadEnd (a : Nat) := ¬Guard a a ∨ ∃ M, ∀ i, run a i≤M

theorem clash {a b n m d : Nat} (x : Family a n) (y : Family b m)
    (ne : 3^n-1≠3^m-1) (h : run (3^n-1) d=run (3^m-1) d) :
    BadEnd a ∨ BadEnd b := by
  obtain ⟨_,u,_,_,_,_,⟨i,p⟩,_⟩ := x
  obtain ⟨_,v,_,_,_,_,⟨j,q⟩,_⟩ := y
  have e : run a (i+d)=run b (j+d) := by rw [shifted,shifted b,p,q,h]
  rcases Nat.lt_trichotomy a b with l|l|l
  · exact .inr (.inl (fun g => Nat.not_lt_of_ge (g _ a _ u e) l))
  · subst b
    have ij : i≠j := fun r => ne (by rw [← p,← q,r])
    have rep {s t : Nat} (lt : s<t) (z : run a s=run a t) : BadEnd a := by
      obtain ⟨B,k⟩ := PairTrace.bound (fun r w => run a r=w)
        (fun r => ⟨_,fun _ g => Nat.le_of_eq g.symm⟩) t
      right
      refine ⟨B,fun r => ?_⟩
      obtain ⟨c,f,w⟩ := GuardRepeat.reduce lt z r
      exact k _ (Nat.le_of_lt f) _ w
    by_cases k : i<j
    · exact .inl (rep (by omega) e)
    · exact .inl (rep (by omega) e.symm)
  · exact .inl (.inl (fun g => Nat.not_lt_of_ge (g _ b _ v e.symm) l))

theorem ceiling (a : Nat) : ∃ N, ∀ n, BadEnd a ∧ Family a n → n≤N := by
  by_cases p : BadEnd a
  · rcases p with f|⟨B,b⟩
    · apply Classical.byContradiction
      intro z
      apply f
      apply pass.mpr
      intro d
      apply Classical.byContradiction
      intro h
      exact z ⟨d,fun n g => Nat.le_of_not_gt fun l =>
        h (finite g.2.2.2.2.2.2.1 d (Nat.le_of_lt l))⟩
    · refine ⟨B,fun n g => ?_⟩
      obtain ⟨i,e⟩ := g.2.2.2.2.2.2.2.1
      have y := b i
      have := Nat.lt_two_pow_self (n:=n)
      have := Nat.pow_le_pow_left (by decide : 2≤3) n
      omega
  · exact ⟨0,fun n g => (p g.1).elim⟩

theorem pair (k : Nat) :
    ∃ a n, (n=29+64*k ∨ n=31+64*k) ∧ BadEnd a ∧ Family a n := by
  let n := 29+64*k
  obtain ⟨a,x⟩ := summit (n:=n) (by unfold n;omega) (by unfold n;omega)
  obtain ⟨b,y⟩ := summit (n:=n+2) (by unfold n;omega) (by unfold n;omega)
  have p : run (3^n-1) 8=run (3^(n+2)-1) 8 := by
    rw [Nat.pow_add 3 n 2,Nat.mul_comm (3^n)]
    exact (RiseClock.extend GuardMersenne.row (GuardMersenne.residue k)).symm
  have ne : 3^n-1≠3^(n+2)-1 := by
    have : 0<3^n := Nat.pow_pos (by decide)
    rw [Nat.pow_add 3 n 2];omega
  rcases clash (a:=a) (b:=b) x y ne p with f|f
  · exact ⟨a,n,.inl rfl,f,x⟩
  · exact ⟨b,n+2,.inr (by unfold n;omega),f,y⟩

theorem unbounded (B : Nat) :
    ∃ a>B, Candidates a ∧ BadEnd a ∧ ∃ n, Family a n := by
  obtain ⟨L,h⟩ := PairTrace.bound (fun a n => BadEnd a ∧ Family a n) ceiling B
  obtain ⟨a,n,e,p,q⟩ := pair L
  exact ⟨a,Nat.lt_of_not_ge fun l => by have := h _ l n ⟨p,q⟩;omega,
    ⟨q.2.2.2.1,q.2.2.2.2.1⟩,p,n,q⟩
#print axioms clash
#print axioms pair
#print axioms unbounded
end SummitConflict
