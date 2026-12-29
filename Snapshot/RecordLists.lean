import NegativeRoute
import Proofs.ClockProgress
namespace RecordLists
open CrossScale Clock24 ChargeLanding SpineShift FirstClock PortalUnion
open OddCharge TripleAverage HubVariance ClockProgress NegativeRoute

-- Split the two clocks across the common record, with variable final port.
theorem through {x y b d s t w z n i : Nat}
    (p : Node x y b d s (t+1) 0) (port : run b t=w)
    (cut : run b n=z) (late : run z i=w) (idx : n+i=t) :
    Port x w t ∧ Record x n z s (odds b n) ∧
    run y (d+t)=w ∧ odds y (d+t)+w%2=odds x (t+1) ∧
    odds b n+s+odds z i+w%2=odds x (t+1) := by
  have f := p.2.2
  have a := f.1.1
  have c := f.1.2
  rw [run,port] at a
  rw [odds,port] at c
  have g : run z (i+1)=run x (n+(i+1)) := by
    rw [run,late,← Nat.add_assoc,idx,a]
  have h : odds b t=odds b n+odds z i := by rw [← idx,splitOdds,cut]
  have b1 := p.2.1
  refine ⟨⟨a,fun e => f.2 t (by omega) (port.trans e)⟩,⟨i+1,g,?_⟩,?_,?_,by omega⟩
  · rw [odds,late,← Nat.add_assoc n,idx];omega
  · rw [shifted,p.1,port]
  · rw [splitOdds,p.1];omega

-- Same label (s,d) at a fixed negative record implies the same source key.
theorem sameKey {x y v b c z d s t u i j : Nat} (free : Free x)
    (p : Node x y b d s t 0) (q : Node x v c d s u 0)
    (a : Via x b z s t i) (g : Via x c z s u j) :
    i=j ∧ t=u ∧ WordCover.EqWord (d+i) y v := by
  obtain ⟨h,k,o⟩ := PortalUnion.lock free a g
  subst j
  refine ⟨rfl,k,?_,?_⟩
  · rw [shifted,shifted v,p.1,q.1,a.2.2,g.2.2]
  · rw [splitOdds,splitOdds v,p.1,q.1]
    have := p.2.1
    have := q.2.1
    omega

-- Two successive domination inequalities, not probabilistic independence.
-- f[z,l] is selected mass at slot l, g the mass before restricting d,
-- B the mass of the enlarged record. E,F are additive errors.
theorem twoStage (Z M K L : Nat) (f g E F : Nat → Nat → Nat) (B : Nat → Nat)
    (first : ∀ z<Z, ∀ a<M, K*f z a ≤ g z a + E z a)
    (second : ∀ z<Z, ∀ a<M, L*g z a ≤ B z + F z a) :
    (L*K)*bill (fun z => bill (f z) M) Z ≤
    M*bill B Z + bill (fun z => bill (F z) M) Z + L*bill (fun z => bill (E z) M) Z := by
  rw [← scale,← scale M,← scale L,← add,← add]
  apply mono
  intro z hz
  rw [← scale,← SpineMass.flat M,← scale L,← add,← add]
  apply mono
  intro a ha
  have h := Nat.mul_le_mul_left L (first z hz a ha)
  rw [Nat.mul_add,← Nat.mul_assoc] at h
  have g1 := second z hz a ha
  omega

#print axioms through
#print axioms sameKey
#print axioms twoStage
end RecordLists
