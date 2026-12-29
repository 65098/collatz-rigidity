import SeedMass
namespace MultiCover
open CrossScale Clock24 WordCover CoverBudget FoldShell OddCharge TripleAverage
open Classical
noncomputable def rem (N d b B : Nat) :=
  bill (fun i => bit (¬ Covered (fun y => b≤y ∧ y<b+B) (2*N) d (b+i))) B
noncomputable def tail (N d b B : Nat) :=
  bill (fun i => miss (2*N) (run (b+i) d)) B

theorem multi (N d b a B : Nat) (p : 0<a) (e : B=2^a) (h : 2^d≤N)
    (hi : b+B≤2*N) :
    sum live b B ≤ tail N d b B ∧ tail N d b B ≤ rem N d b B ∧
    rem N d b B ≤ sum (miss (2*N)) b B ∧
    B*rem N d b B ≤ B*tail N d b B +
      16*(bill (fun i => failures d b B (b+i)) B + B*delayed a d b B) := by
  have n : 1≤N := Nat.le_trans (Nat.pow_pos (by decide)) h
  have u (i : Nat) (v : i<B) :=
    WordCover.bound (fun y => b≤y ∧ y<b+B) (2*N) d (b+i) (by omega) ⟨by omega,by omega⟩
  refine ⟨HubVariance.mono _ _ _ (fun i v => (u i v).1),
    HubVariance.mono _ _ _ (fun i v => (u i v).2.1),
    HubVariance.mono _ _ _ (fun i v => (u i v).2.2),?_⟩
  have t := Nat.mul_le_mul_left B (transfer N d b B n (by rw [e];exact Nat.pow_pos (by decide)))
  rw [Nat.mul_add] at t
  exact Nat.le_trans t (Nat.add_le_add_left (few N d a b B h hi
    (by rw [e];exact SeedMass.seeds a b p)) _)

theorem deeper (N d k b B : Nat) (h : d≤k) : rem N k b B ≤ rem N d b B := by
  apply HubVariance.mono
  intro i _
  unfold bit
  split <;> split <;> first | omega | (rename_i no yes; exact False.elim (no (WordCover.mono (Classical.byContradiction yes) h)))

#print axioms multi
#print axioms deeper
end MultiCover
