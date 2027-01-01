import ForestSlotMod
namespace LeftFork
open CrossScale

theorem exact {x y t : ℕ} (E : run x t=run y t) (F : ∀ d<t,run x d≠run y d)
    (P : 0<t) :
    run x t%3=2 ∧
    ((run x t%9=2 ∨ run x t%9=8) ↔
     (run x (t-1)%3≠0 ∧ run y (t-1)%3≠0)) := by
  cases t with
  | zero => omega
  | succ t =>
    have := F t (Nat.lt_succ_self t)
    rw [run,run] at E
    rw [Nat.succ_sub_one,run]
    unfold CrossScale.T at E ⊢
    split_ifs at E ⊢ <;> omega

theorem positive {x y t : ℕ} (E : run x t=run y t) (F : ∀ d<t,run x d≠run y d)
    (P : 0<t) (X:x%3≠0) (Y:y%3≠0) : run x t%9=2 ∨ run x t%9=8 :=
  (exact E F P).2.mpr ⟨GateTest.unit x _ X, GateTest.unit y _ Y⟩

#print axioms exact
#print axioms positive
end LeftFork
