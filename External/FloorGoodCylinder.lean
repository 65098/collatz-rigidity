import UnitWordBounds

/-! Keep the prefix-restricted mass before completion, and allow a short
positive suffix while retaining a lower slope at every prefix. -/
namespace FloorGoodCylinder
open UnitBudget UnitBudgetPrice UnitWord UnitTail

theorem cylinder : ∃ m a I : ℕ, ∀ i ≥ I, ∀ y : ℕ,
    y ≡ a [MOD 3^m] → 1/4 ≤ G 500 i y := by
  obtain ⟨mass,period,step,_⟩ := UnitWord.bounds
  obtain ⟨M,l,t⟩ := choose_start (paid (charge 500)) 32
  obtain ⟨a,_,q⟩ := pick (mass M l)
  refine ⟨depth M,a,M+1,?_⟩
  intro i u y h
  have s : 1/2 ≤ G 500 M y := by rwa [period M l y a h]
  have v := t (i-1) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ i)] at v
  linarith only [s,v,telescope step l y (show M ≤ i by omega)]

theorem sum_ge {w : List ℕ} (p : ∀ e ∈ w, 0<e) : w.length ≤ w.sum := by
  induction w with
  | nil => simp
  | cons a w ih =>
    have r := ih (fun e h => p e (List.mem_cons_of_mem a h))
    have d := p a (List.mem_cons_self ..)
    rw [List.length_cons,List.sum_cons]
    omega

theorem append {i : ℕ} {u w : List ℕ} (a : u ∈ good 500 i)
    (p : ∀ e ∈ w, 0<e) (l : w.length ≤ i/32+1) :
    ∀ j ≤ (u++w).length, 18*j ≤ 10*((u++w).take j).sum+5010 := by
  obtain ⟨r,_,s⟩ := mem_good.mp a
  intro j hj
  rw [List.length_append,r] at hj
  rw [List.take_append,r]
  by_cases d : j ≤ i
  · rw [Nat.sub_eq_zero_of_le d,List.take_zero,List.append_nil]
    have := (s j d).1
    omega
  have v := (s i le_rfl).1
  rw [List.take_of_length_le r.le] at v
  rw [List.take_of_length_le (show u.length ≤ j by omega),List.sum_append]
  have t := sum_ge (w:=w.take (j-i)) (fun e h => p e (List.mem_of_mem_take h))
  rw [List.length_take] at t
  omega

#print axioms cylinder
#print axioms append
end FloorGoodCylinder
