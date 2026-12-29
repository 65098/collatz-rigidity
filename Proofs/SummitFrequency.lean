import Summit16
import Proofs.SummitTripleFailure

namespace SummitFrequency
open GuardSummit SummitTripleFailure PrimitiveRoots OddCharge WordCover SummitConflict

/-- Count indices of odd exponents, allowing repeated least roots. -/
def Event (B n : Nat) := ∃ a>B, Family a n ∧ Fails a n

theorem group (k : Nat) :
    ∃ r<3, Event 0 (1885+16384*k+2*r) := by
  obtain ⟨p,q⟩ := Summit16.sync k
  obtain ⟨a,v,w,x,f⟩ := pick (d:=16) (n:=1885+16384*k)
    (m:=1885+16384*k+2) (k:=1885+16384*k+4)
    (by omega) (by omega) (by omega) (by decide) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) p q
  have l : 0<a := Nat.lt_trans (by decide : 0<1) x.1
  have e : ∃ r<3, 1885+16384*k+2*r=v := by
    rcases w with h|h|h
    · exact ⟨0,by decide,by omega⟩
    · exact ⟨1,by decide,by omega⟩
    · exact ⟨2,by decide,by omega⟩
  obtain ⟨r,b,t⟩ := e
  exact ⟨r,b,by rw [t];exact ⟨a,l,x,f⟩⟩

private theorem blocks (P : Nat → Prop) (D : Nat)
    (h : ∀ k<D, ∃ r<3, P (8192*k+r)) : D≤tally P (8192*D) := by
  have ones (n : Nat) : tally (fun _ => True) n=n := by
    unfold tally
    induction n with
    | zero => rfl
    | succ n ih => rw [bill,ih];simp [bit]
  have b := sumCover (fun _ => True) P (fun i k => 8192*k≤i ∧ i<8192*k+3)
    D (8192*D) 1 (by
      intro k l _
      obtain ⟨r,p,q⟩ := h k l
      exact ⟨8192*k+r,by omega,q,by omega⟩) (by
      intro i _ _
      unfold tally
      apply FloorUnion.cover _ (fun _ k => 8192*k≤i ∧ i<8192*k+3)
      · exact fun k _ q => ⟨0,by decide,q⟩
      · intro _ _ k _ l _ u v;omega)
  rwa [ones,Nat.one_mul] at b

theorem count (D : Nat) :
    D≤tally (fun i => Event 0 (1885+2*i)) (8192*D) := by
  apply blocks
  intro k _
  obtain ⟨r,b,h⟩ := group k
  exact ⟨r,b,by rwa [show 1885+2*(8192*k+r)=1885+16384*k+2*r by omega]⟩

/-- For any root cutoff, every sufficiently late block of D consecutive
groups still contributes at least D different failing exponents. -/
theorem tail (B : Nat) :
    ∃ L, ∀ s≥L, ∀ D : Nat,
      D≤tally (fun i => Event B (1885+16384*s+2*i)) (8192*D) := by
  obtain ⟨L,g⟩ := PairTrace.bound (fun a n => BadEnd a ∧ Family a n) ceiling B
  refine ⟨L,?_⟩
  intro s hs D
  apply blocks
  intro k _
  obtain ⟨r,b,a,_,x,f⟩ := group (s+k)
  have high : B<a := Nat.lt_of_not_ge fun le => by
    have := g a le _ ⟨.inl f.1,x⟩
    omega
  refine ⟨r,b,?_⟩
  rw [show 1885+16384*s+2*(8192*k+r)=1885+16384*(s+k)+2*r by omega]
  exact ⟨a,high,x,f⟩

end SummitFrequency
