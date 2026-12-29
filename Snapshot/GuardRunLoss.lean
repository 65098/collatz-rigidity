-- Lean 4.19 and 4.30-rc2. Pointwise loss independent of the shell hypothesis.
import GuardRunPack
namespace GuardRunLoss
open GuardRunBoundary GuardRunPack PrimitiveRoots WordCover

theorem charge (P : Nat → Prop) (k r h M B : Nat) (Z : Nat → Nat)
    (cost : bits k r (limit r (h+2))≤B) :
    tally P (2*2^h) ≤ 2^B*M+tally (fun t => P t ∧ Avoid r M Z t) (2*2^h) := by
  let I := limit r (h+2)
  apply Nat.le_trans (GuardRunPack.split P (Hit r I M Z) _)
  apply Nat.add_le_add
  · exact Nat.le_trans (many k r I M _ Z)
      (Nat.mul_le_mul_right M (Nat.pow_le_pow_right (by decide) cost))
  unfold tally
  apply HubVariance.mono
  intro t l
  by_cases b : P t ∧ ¬Hit r I M Z t
  · have u : Avoid r M Z t := by
      intro j m s v i e
      have w : t+1<2^(h+2) := by
        rw [Nat.pow_add,show 2^2=4 by decide];have := Nat.two_pow_pos h;omega
      exact b.2 ⟨j,m,s,v,i,bound (pad e v) w (Nat.succ_pos _),e⟩
    simp [bit,b,u]
  · simp [bit,b]

theorem half (P : Nat → Prop) {r h M : Nat} (Z : Nat → Nat)
    (lo : 128*(r*r)≤h) (p : 1≤r) (hi : h<128*((r+1)*(r+1)))
    (room : M≤2^(h/4)) :
    tally P (2*2^h) ≤ 2^(h/2)+tally (fun t => P t ∧ Avoid r M Z t) (2*2^h) := by
  apply Nat.le_trans (charge P _ r h M _ Z (rate p hi))
  apply Nat.add_le_add_right
  apply Nat.le_trans (Nat.mul_le_mul_left _ room)
  rw [← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

#print axioms half
end GuardRunLoss
