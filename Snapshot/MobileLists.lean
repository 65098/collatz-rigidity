-- Lean 4.19.0. Uses PrimitiveRoots.sumCover and MobileSuffix.
import PrimitiveRoots
import MobileSuffix
namespace MobileLists
open CrossScale Clock24 FloorVisits OddCharge WordCover Classical MobileSuffix PrimitiveRoots

def Repeats (y a n m : Nat) (f : Nat → Nat) (j : Nat) :=
  ∃ b<m, ∃ z i, i<n ∧ RootCut y a (f b) j z i

def Exceptional (y H n j : Nat) := ∃ i<n, 2^H ∣ run y i ∧
    ∃ z, Cut y j z i

theorem sameBand {y k j z v i : Nat} (p : Cut y j z i) (r : Cut y k v i) : j=k := by
  have h := p.2.1.symm.trans r.2.1
  subst v
  rcases Nat.lt_trichotomy j k with e|e|e
  · have l := distance r p (Nat.le_of_lt e) rfl;omega
  · exact e
  · have l := distance p r (Nat.le_of_lt e) rfl;omega

theorem exceptional (y H n L : Nat) :
    tally (Exceptional y H n) L ≤ tally (fun i => 2^H ∣ run y i) n := by
  have p : tally (Exceptional y H n) L ≤ 1*tally (fun i => 2^H ∣ run y i) n := by
    apply sumCover _ _ (fun i j => ∃ z, Cut y j z i)
    · rintro j _ ⟨i,t,b,c⟩
      exact ⟨i,t,b,c⟩
    · intro i _ _
      unfold tally
      apply CollatzResearch.exclusiveBill
      rintro j _ k _ ⟨z,p⟩ ⟨v,r⟩
      exact sameBand p r
  simpa using p

theorem listBound (y a H n L m : Nat) (f : Nat → Nat) :
    tally (Repeats y a n m f) L ≤ H*m + tally (fun i => 2^H ∣ run y i) n := by
  let R := fun b j => ∃ z i, RootCut y a (f b) j z i ∧ ¬2^H ∣ z
  let P := fun j => ∃ b<m, R b j
  have w : tally P L ≤ H*tally (fun _ => True) m := by
    apply sumCover _ _ R
    · rintro j _ ⟨b,u,g⟩
      exact ⟨b,u,trivial,g⟩
    · intro j _ _
      exact multiplicity y a (f j) L H
  have h (k : Nat) : tally (fun _ => True) k=k := by
    unfold tally
    induction k with
    | zero => rfl
    | succ k ih => rw [bill,ih];simp [bit]
  rw [h] at w
  apply Nat.le_trans _ (Nat.add_le_add w (exceptional y H n L))
  unfold tally
  rw [← TripleAverage.add]
  apply HubVariance.mono
  intro j _
  by_cases u : Repeats y a n m f j
  · rw [bit,if_pos u]
    obtain ⟨b,t,z,i,v,r⟩ := u
    by_cases d : 2^H ∣ z
    · have e : Exceptional y H n j := ⟨i,v,by rwa [r.1.2.1],z,r.1⟩
      simp [bit,e]
    · have e : P j := ⟨b,t,z,i,r,d⟩
      simp [bit,e]
  · simp [bit,u]
#print axioms listBound
end MobileLists
