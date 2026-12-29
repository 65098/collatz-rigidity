-- Lean 4.19.0. PairCycle and PairDelay. The map F is fixed per side;
-- it cannot read the other source. No injectivity or stationarity assumption.
import PairCycle
namespace PairLaw
open CrossScale PairCycle PairTrace PairDelay FloorRoot PrimitiveRoots OddCharge WordCover Classical

def PairEvent (P : Nat → Nat → Prop) (x y : Nat) :=
  ∃ i j, First x y i ∧ First y x j ∧ P (run x i) (run y j)

def Lost (F : Nat → Nat) (x y : Nat) :=
  ¬Hits (F x) x ∨ Hits (F x) y

theorem replace {F G : Nat → Nat} {x y : Nat} (p : ¬Lost F x y) (q : ¬Lost G y x)
    (P : Nat → Nat → Prop) : PairEvent P x y ↔ PairEvent P (F x) (G y) := by
  have a : Hits (F x) x := Classical.byContradiction fun h => p (.inl h)
  have b : Hits (G y) y := Classical.byContradiction fun h => q (.inl h)
  obtain ⟨i,e⟩ := a
  obtain ⟨j,f⟩ := b
  exact shiftValues e f (fun h => p (.inr h)) (fun h => q (.inr h)) P

-- Uniform in every event of the two first values, including inequality.
theorem discrepancy (F G : Nat → Nat) (N M R S : Nat)
    (p : ∀ y, tally (fun i => Lost F (N+i) y) N ≤ R)
    (q : ∀ x, tally (fun v => Lost G (M+v) x) M ≤ S) (P : Nat → Nat → Prop) :
    pairs N M (fun i v => ¬(PairEvent P (N+i) (M+v) ↔
      PairEvent P (F (N+i)) (G (M+v)))) ≤ M*R + N*S := by
  let f := fun i v => bit (Lost F (N+i) (M+v))
  let g := fun i v => bit (Lost G (M+v) (N+i))
  have u (n : Nat) (h : Nat → Nat) (b : Nat) (l : ∀ i, h i≤b) :
      bill h n≤n*b := by
    induction n with
    | zero => simp [bill]
    | succ n ih => rw [bill,Nat.succ_mul];exact Nat.add_le_add ih (l _)
  apply Nat.le_trans _ (Nat.add_le_add
    (show bill (fun i => bill (f i) M) N≤M*R by
      rw [TripleAverage.swap f];exact u M _ R (fun v => p (M+v)))
    (show bill (fun i => bill (g i) M) N≤N*S by exact u N _ S (fun i => q (N+i))))
  unfold pairs
  rw [← TripleAverage.add]
  apply HubVariance.mono
  intro i _
  rw [← TripleAverage.add]
  apply HubVariance.mono
  intro v _
  unfold f g bit
  by_cases a : Lost F (N+i) (M+v)
  · rw [if_pos a];split <;> omega
  by_cases b : Lost G (M+v) (N+i)
  · rw [if_pos b];split <;> omega
  · rw [if_neg (fun h => h (replace a b P))];omega

theorem paid {j N k i y z t : Nat} {F : Nat → Nat}
    (l : FloorVisits.Landing (2^j) (N+i) z t)
    (e : F (N+i)=run z (9*k)) (p : Lost F (N+i) y) :
    DelaySchedule.Catch j N k 1 (fun _ => y) i := by
  have h : run (N+i) (t+9*k)=F (N+i) := by rw [Clock24.shifted,l.1,e]
  rcases p with u|⟨r,g⟩
  · exact False.elim (u ⟨_,h⟩)
  · exact ⟨z,t,l,t+9*k,Nat.le_refl _,0,by decide,r,g.trans h.symm⟩
#print axioms discrepancy
#print axioms paid
end PairLaw
