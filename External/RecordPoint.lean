import RecordEncode
import RecordSplit

/-! Cut an actual Syracuse path at the minimum inverse-word deviation. -/
namespace RecordShare
open Finset Q1Retention PeriodSpine UnitWord RecordEncode RecordSplit CrossScale
noncomputable section

def t (b j : ℕ) := (right (word b j)).length
def r (b j : ℕ) := (left (word b j)).length
def z (b j : ℕ) := S^[t b j] b

theorem time (b j : ℕ) : t b j + r b j = j := by
  have e := congrArg List.length (concat (word b j))
  rw [List.length_append,RecordEncode.length] at e
  exact (Nat.add_comm ..).trans e.symm

theorem pieces (b j : ℕ) :
    fast (word (z b j) (r b j)) ∧ slow 0 (word b (t b j)) := by
  have e := RecordEncode.add b (t b j) (r b j)
  rw [time] at e
  have a := e.symm.trans (concat (word b j))
  have l := congrArg (List.take (r b j)) a
  have d := congrArg (List.drop (r b j)) a
  have y : (left (word b j)).length = r b j := rfl
  simp only [List.take_append, RecordEncode.length, y, Nat.sub_self,List.take_zero,
    List.append_nil,List.take_of_length_le y.le,
    List.take_of_length_le (RecordEncode.length _ _).le] at l
  simp only [List.drop_append, RecordEncode.length, y, Nat.sub_self,List.drop_zero,
    List.nil_append,List.drop_of_length_le y.le,
    List.drop_of_length_le (RecordEncode.length _ _).le] at d
  rw [z,l,d]
  exact ⟨left_fast _,right_slow _⟩

def enters (x b i j : ℕ) : Prop :=
  S^[j] b = S^[i] x ∧ ∀ k<j, ∀ l, S^[k] b ≠ S^[l] x

variable {x b i j : ℕ}

theorem cut (a : enters x b i j) : enters x (z b j) i (r b j) := by
  have e := time b j
  constructor
  · rw [z,← Function.iterate_add_apply,Nat.add_comm,time]
    exact a.1
  intro k hk l
  rw [z,← Function.iterate_add_apply]
  exact a.2 _ (by omega) l

theorem unique (h : Function.Injective (run x)) {i' j' : ℕ}
    (a : enters x b i j) (d : enters x b i' j') : i=i' ∧ j=j' := by
  have e : j=j' := by
    rcases lt_trichotomy j j' with u|u|u
    · exact False.elim (d.2 j u i a.1)
    · exact u
    exact False.elim (a.2 j' u i' d.1)
  subst j'
  by_cases p : 0<x
  · exact ⟨inj p h (a.1.symm.trans d.1),rfl⟩
  have q : run x 0 = run x 1 := by simp [show x=0 by omega,run,T]
  have := h q
  omega

#print axioms pieces
#print axioms cut
#print axioms unique
end
end RecordShare

