import RootGap
import RootMixBound
import RecordEncode

/-! A total mass bound for all clocks sharing the same odd length. -/
namespace RootGap
open Finset UnitWord UnitBudgetWords StreamEdge Q1Retention
noncomputable section
variable {n y : ℕ} {D : ℝ}

theorem mass {A : Finset (List ℕ)} (p : 0<D) (t : 0<y)
    (a : ∀ w ∈ A, legal y w ∧ w.length=n ∧ ∀ j : ℕ, 0<j → j≤n →
      (y:ℝ)*3^j.sqrt/D ≤ endpoint y (w.take j)) :
    (∑ w ∈ A, factor n w.sum) ≤ RootMix.C*(9*D+1) := by
  apply le_trans _ (RootMix.bound (by positivity) (positions p t a))
  apply le_of_eq
  apply sum_congr rfl
  intro w hw
  rw [kernel,if_pos (a w hw).1,PeriodPath.init,mul_one,(a w hw).2.1]

theorem location {b j : ℕ} (o : b%2=1) (l : j ≤ n) :
    endpoint (S^[n] b) ((RecordEncode.word b n).take j) = S^[n-j] b := by
  have q := RecordEncode.add b (n-j) j
  rw [Nat.sub_add_cancel l] at q
  rw [q]
  have a := RecordEncode.length (S^[n-j] b) j
  have e : ∀ w : List ℕ, (RecordEncode.word (S^[n-j] b) j ++ w).take j =
      RecordEncode.word (S^[n-j] b) j := by
    intro w
    conv => lhs; arg 1; rw [←a]
    rw [List.take_left]
  rw [e]
  have u := (RecordEncode.decode_word (PeriodSpine.oddIter (by omega) o (n-j)) j).1
  rw [←Function.iterate_add_apply,Nat.add_sub_of_le l] at u
  exact u

theorem actual {B : Finset ℕ} (p : 0<D) (t : 0<y)
    (a : ∀ b ∈ B, b%2=1 ∧ S^[n] b=y ∧ ∀ j : ℕ, 0<j → j≤n →
      (y:ℝ)*3^j.sqrt/D ≤ S^[n-j] b) :
    (∑ b ∈ B, weight b n / b) ≤ RootMix.C*(9*D+1)/y := by
  let W := fun b => RecordEncode.word b n
  have e (b) (hb : b ∈ B) : endpoint y (W b)=b := by
    rw [←(a b hb).2.1]
    exact (RecordEncode.decode_word (a b hb).1 n).1
  have d : Set.InjOn W B := by
    intro b hb c hc f
    exact (e b hb).symm.trans ((congrArg (endpoint y) f).trans (e c hc))
  have k := mass (A:=B.image W) (n:=n) p t (by
    intro w hw
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hw
    obtain ⟨o,f,g⟩ := a b hb
    refine ⟨?_,RecordEncode.length b n,?_⟩
    · rw [←f]
      exact (RecordEncode.decode_word o n).2
    intro j l r
    have h := location o r
    rw [f] at h
    exact (g j l r).trans_eq (by rw [h]))
  rw [sum_image d] at k
  apply le_trans _ (div_le_div_of_nonneg_right k (by positivity))
  rw [sum_div]
  apply le_of_eq
  apply sum_congr rfl
  intro b hb
  rw [←(a b hb).2.1]
  exact RecordEncode.exact (a b hb).1 n

#print axioms mass
#print axioms location
#print axioms actual
end
end RootGap
