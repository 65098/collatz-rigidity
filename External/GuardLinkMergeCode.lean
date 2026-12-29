-- Lean 4.30.0-rc2. One code determines all post-descent vertices and both clocks.
import GuardLinkMergeArm
namespace GuardLinkMergeCode
open ForestGateFamily GuardDualTable GuardLinkFlowReal CrossScale Clock24 FloorVisits
open ForestLotDescent GuardLinkMergeArm
variable {n : ℕ} {D E : Data n}
abbrev Times (n : ℕ) := Fin (n+1) → Bool → ℕ
abbrev Slot (n : ℕ) := Fin (2*M n)
abbrev Key (n : ℕ) := Fin (2^width n) × GuardDualSync.Code n ×
    (Fin (n+1) → Bool → Slot n × Slot n × Slot n)
def key (D : Data n) (t : Times n) : Key n :=
  let f := fun x => (⟨x%(2*M n),Nat.mod_lt _ (by unfold M;omega)⟩ : Slot n)
  (⟨_,fits D⟩,GuardDualSync.key D,fun j b =>
    (f (t j b),f (odds (out D j b) (t j b)),f (run (out D j b) (t j b))))
def Together (D E : Data n) (t : Times n) :=
  GuardDualSync.same D E ∧ top D=top E ∧
  ∀ j b,Hit D j b (t j b) ∧ Hit E j b (t j b) ∧
    run (out D j b) (t j b)=run (out E j b) (t j b) ∧
    odds (out D j b) (t j b)=odds (out E j b) (t j b)

theorem decode (a : 2^128≤n) (p : Ok D) (q : Ok E) {t u : Times n}
    (r : ∀ j b,Hit D j b (t j b)) (s : ∀ j b,Hit E j b (u j b))
    (e : key D t=key E u) : Together D E t := by
  have w : top D=top E := congrArg (fun k : Key n => k.1.val) e
  have g := GuardDualSync.decode p q (show GuardDualSync.key D=GuardDualSync.key E from congrArg (fun k : Key n => k.2.1) e)
  refine ⟨g,w,?_⟩
  intro j b
  have h : height n<2*M n := by
    have := Nat.pow_le_pow_left (by omega : n+1≤n+2) 6
    unfold height M;omega
  have get (D : Data n) (v : Times n) (l : Hit D j b (v j b)) :
      let z := (key D v).2.2 j b
      (z.1.val,z.2.1.val,z.2.2.val)=(v j b,odds (out D j b) (v j b),run (out D j b) (v j b)%(2*M n)) := by
    exact Prod.ext (Nat.mod_eq_of_lt (l.1.trans_lt h))
      (Prod.ext (Nat.mod_eq_of_lt ((ForestGateFiber.oddCount ..).trans_lt (l.1.trans_lt h))) rfl)
  have d := get D t (r j b)
  rw [e] at d
  have m := d.symm.trans (get E u (s j b))
  simp only [Prod.mk.injEq] at m
  have y := s j b
  rw [←m.1] at y
  obtain ⟨eq,o,v⟩ := m
  rw [←eq] at o v
  have C : clock D j b=clock E j b ∧ odds (source D j b) (clock D j b)=odds (source E j b) (clock E j b) := by
    cases b
    · exact ⟨(g j).2.1,(g j).2.2.2.1⟩
    exact ⟨(g j).2.2.1,(g j).2.2.2.2⟩
  have P : odds (source D j b) (clock D j b+t j b)=odds (source E j b) (clock E j b+t j b) := by
    rw [ChargeLanding.splitOdds,ChargeLanding.splitOdds (source E j b),C.2,
      (data a p j b).2.1.1,(data a q j b).2.1.1,o]
  refine ⟨r j b,y,?_,o⟩
  have l := close a p q w (g j).1 (r j b) y C.1 P
  have l' := close a q p w.symm (g j).1.symm y (r j b) C.1.symm P.symm
  have v1 := Nat.mod_add_div (run (out D j b) (t j b)) (2*M n)
  have v2 := Nat.mod_add_div (run (out E j b) (t j b)) (2*M n)
  rcases lt_trichotomy (run (out D j b) (t j b)/(2*M n)) (run (out E j b) (t j b)/(2*M n)) with f|f|f
  · have i := Nat.mul_le_mul_left (2*M n) (Nat.succ_le_iff.mpr f)
    rw [Nat.mul_succ] at i;omega
  · rw [f,v] at v1;omega
  have i := Nat.mul_le_mul_left (2*M n) (Nat.succ_le_iff.mpr f)
  rw [Nat.mul_succ] at i;omega
#print axioms decode
end GuardLinkMergeCode
