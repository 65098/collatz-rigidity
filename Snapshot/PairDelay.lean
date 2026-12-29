-- Lean 4.19.0. PairTrace and DelaySchedule. First means along x.
import PairTrace
import DelaySchedule
namespace PairDelay
open CrossScale Clock24 PairTrace FloorRoot FloorVisits DelaySchedule SharedTrace
open Classical PrimitiveRoots OddCharge WordCover

def Clear (x y p : Nat) := ∀ i≤p, ¬Hits (run x i) y

theorem clear {N i j z t k y : Nat} (l : Landing (2^j) (N+i) z t)
    (e : ¬Catch j N k 1 (fun _ => y) i) : Clear (N+i) y (t+9*k) := by
  rintro u b ⟨r,g⟩
  exact e ⟨z,t,l,u,b,0,by decide,r,g⟩

theorem shiftHit {x y p q : Nat} (b : Clear y x q) (r : Nat) :
    Hits (run (run x p) r) (run y q) ↔ Hits (run x (p+r)) y := by
  rw [← shifted]
  constructor
  · rintro ⟨i,h⟩
    exact ⟨q+i,by rw [shifted,h]⟩
  · rintro ⟨i,h⟩
    have l : q<i := Nat.lt_of_not_ge (fun g => b i g ⟨p+r,h.symm⟩)
    exact ⟨i-q,by rw [← shifted,Nat.add_sub_of_le (by omega),h]⟩

theorem iffFirst {x y p q : Nat} (a : Clear x y p) (b : Clear y x q) (r : Nat) :
    First (run x p) (run y q) r ↔ First x y (p+r) := by
  constructor
  · rintro ⟨e,g⟩
    refine ⟨(shiftHit b r).mp e,?_⟩
    intro i l h
    by_cases v : i≤p
    · exact a i v h
    · apply g (i-p) (by omega)
      apply (shiftHit b (i-p)).mpr
      rwa [Nat.add_sub_of_le (by omega)]
  · rintro ⟨e,g⟩
    exact ⟨(shiftHit b r).mpr e,fun i l h => g (p+i) (by omega) ((shiftHit b i).mp h)⟩

def Event (P : Nat → Prop) (x y : Nat) := ∃ t, First x y t ∧ P (run x t)

theorem shiftEvent {x y p q : Nat} (a : Clear x y p) (b : Clear y x q)
    (P : Nat → Prop) : Event P x y ↔ Event P (run x p) (run y q) := by
  constructor
  · rintro ⟨t,e,g⟩
    have h : p<t := Nat.lt_of_not_ge (fun s => a t s e.1)
    refine ⟨t-p,(iffFirst a b _).mpr ?_,?_⟩
    · rwa [Nat.add_sub_of_le (by omega)]
    · rwa [← shifted,Nat.add_sub_of_le (by omega)]
  · rintro ⟨t,e,g⟩
    exact ⟨p+t,(iffFirst a b _).mp e,by rwa [shifted]⟩

theorem reduce {N M i v j k z w t s : Nat} (P : Nat → Prop)
    (l : Landing (2^j) (N+i) z t) (r : Landing (2^j) (M+v) w s)
    (a : ¬Catch j N k 1 (fun _ => M+v) i)
    (b : ¬Catch j M k 1 (fun _ => N+i) v) :
    Event P (N+i) (M+v) ↔ Event P (run z (9*k)) (run w (9*k)) := by
  have h := shiftEvent (clear l a) (clear r b) P
  rw [shifted,shifted (M+v),l.1,r.1] at h
  exact h

noncomputable def pairs (N M : Nat) (f : Nat → Nat → Prop) :=
  bill (fun i => bill (fun v => bit (f i v)) M) N

theorem bothCost (N M j k R S : Nat)
    (p : ∀ y, tally (Catch j N k 1 (fun _ => y)) N ≤ R)
    (q : ∀ x, tally (Catch j M k 1 (fun _ => x)) M ≤ S) :
    pairs N M (fun i v => Catch j N k 1 (fun _ => M+v) i ∨
       Catch j M k 1 (fun _ => N+i) v) ≤ M*R+N*S := by
  let f := fun i v => bit (Catch j N k 1 (fun _ => M+v) i)
  let g := fun i v => bit (Catch j M k 1 (fun _ => N+i) v)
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
  split
  next h =>
    rcases h with a|a
    · rw [if_pos a];omega
    · rw [if_pos a];omega
  · omega
#print axioms reduce
#print axioms bothCost
end PairDelay
