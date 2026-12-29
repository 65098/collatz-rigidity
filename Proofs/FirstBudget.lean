import PairDelay

namespace FirstBudget
open PairTrace PairDelay Clock24 CrossScale WordCover OddCharge TripleAverage Classical

def Hit (z x y : Nat) := ∃ t, First x y t ∧ run x t=z

noncomputable def Mass (z d e : Nat) :=
  pairs (2^d) (2^e) (fun i j => Hit z (2^d+i) (2^e+j))

theorem unique {z w x y : Nat} (p : Hit z x y) (q : Hit w x y) : z=w := by
  obtain ⟨i,h,a⟩ := p
  obtain ⟨j,g,b⟩ := q
  rcases Nat.lt_trichotomy i j with r|r|r
  · exact False.elim (g.2 i r h.1)
  · exact a.symm.trans (r.symm ▸ b : run x i=w)
  · exact False.elim (h.2 j r g.1)

theorem single (z : Nat → Nat) (n x y : Nat)
    (distinct : ∀ i<n, ∀ j<n, z i=z j → i=j) :
    bill (fun i => bit (Hit (z i) x y)) n ≤ 1 := by
  induction n with
  | zero => simp [bill]
  | succ n ih =>
    rw [bill]
    by_cases h : Hit (z n) x y
    · have zero : bill (fun i => bit (Hit (z i) x y)) n ≤ bill (fun _ => 0) n := by
        apply HubVariance.mono
        intro i p
        have no : ¬Hit (z i) x y := fun e =>
          Nat.ne_of_lt p (distinct i (by omega) n (by omega) (unique e h))
        simp [bit,no]
      rw [Competition.empty] at zero
      simp [bit,h] at *
      exact zero
    · rw [show bit (Hit (z n) x y)=0 by simp [bit,h],Nat.add_zero]
      exact ih (fun i a j b => distinct i (by omega) j (by omega))

private theorem bound (f : Nat → Nat) (n b : Nat) (h : ∀ i, f i≤b) :
    bill f n≤n*b := by
  induction n with
  | zero => simp [bill]
  | succ n ih => rw [bill,Nat.succ_mul];exact Nat.add_le_add ih (h _)

theorem total (z : Nat → Nat) (n d e : Nat)
    (distinct : ∀ i<n, ∀ j<n, z i=z j → i=j) :
    bill (fun l => Mass (z l) d e) n ≤ 2^d*2^e := by
  unfold Mass pairs
  rw [swap (fun l i => bill (fun j => bit (Hit (z l) (2^d+i) (2^e+j))) (2^e))]
  apply bound
  intro i
  rw [swap (fun l j => bit (Hit (z l) (2^d+i) (2^e+j)))]
  exact Nat.le_trans (bound _ _ 1 (fun j => single z n _ _ distinct)) (by simp)

theorem limit (z : Nat → Nat) (n d e C : Nat)
    (distinct : ∀ i<n, ∀ j<n, z i=z j → i=j) (pos : 0<C)
    (many : ∀ i<n, 2^d*2^e < C*Mass (z i) d e) : n<C := by
  cases n with
  | zero => exact pos
  | succ n =>
    have lower (m : Nat) (p : m≤n+1) :
        m*(2^d*2^e+1) ≤ C*bill (fun i => Mass (z i) d e) m := by
      induction m with
      | zero => simp [bill]
      | succ m ih =>
        rw [Nat.succ_mul,bill,Nat.mul_add C]
        exact Nat.add_le_add (ih (by omega)) (many m p)
    have h := Nat.le_trans (lower _ (Nat.le_refl _))
      (Nat.mul_le_mul_left C (total z _ d e distinct))
    rw [Nat.mul_add,Nat.mul_one] at h
    exact Nat.lt_of_mul_lt_mul_right (by omega : (n+1)*(2^d*2^e)<C*(2^d*2^e))

end FirstBudget
