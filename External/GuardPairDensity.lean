-- External 4.30.0-rc2. SideSplitDensity, GuardFront, GuardPair.
import SideSplitDensity
import GuardFront
import GuardPair
namespace GuardPairDensity
open GuardPair SideSplit SideSplitDensity CrossScale Clock24 GateTest FloorRoot
open StableEntry TwinMinimum PrimitiveRoots TwinDensity OddCharge WordCover Classical

def Four (a B w C L : Nat) :=
  ∀ N≥L, ∀ Q : Nat → Prop, (Q=Strict a ∨ Q=(fun x => ¬Strict a x)) →
    N≤C*tally (fun i => Group a B (2*w) Q (N+i)) N

theorem oneSide {a w : Nat} (u : a%3≠0) (s : Side a w) (g : Guard a a) (B : Nat) :
    ∃ C L, Four a B w C L := by
  have z : ∀ x, Hits a x → Guard a x := fun _ h => (GuardFront.same h).mpr g
  obtain ⟨J,y,b,d,_,_,_,_,f,r⟩ := SideSplit.fork u s B
  have lower {q : Nat} {Q : Nat → Prop} (h : Witness a B (2^J*(2*w)) q Q) :
      Witness a B (2*w) q Q := by
    refine ⟨h.1,h.2.1,?_⟩
    intro x e
    obtain ⟨m,n,t,v⟩ := h.2.2 x e
    exact ⟨m,PortCross.forward n ⟨_,PrimitiveRoots.halve _ _⟩,t,v⟩
  obtain ⟨C,L,h⟩ := positive z (lower f)
  obtain ⟨D,M,k⟩ := positive z (lower r)
  refine ⟨C+D,L+M,?_⟩
  rintro N n Q (rfl|rfl)
  · exact Nat.le_trans (h N (by omega)) (Nat.mul_le_mul_right _ (by omega))
  · exact Nat.le_trans (k N (by omega)) (Nat.mul_le_mul_right _ (by omega))

theorem shared {a t : Nat} (u : a%3≠0) (l : 1<a) (g : Guard a a)
    (p : 0<t) (e : run a t=a) :
    ∃ R, ∀ B, ∃ C L, Four a B (T a) C L ∧ Four a B (T (T a)) C L ∧
      ∀ x y, Hits (2*T a) x → Hits (2*T (T a)) y → Locked a R x y := by
  obtain ⟨R,w⟩ := lock u l g p e
  obtain ⟨s,r,_⟩ := GuardPair.adjacent u l g p e
  refine ⟨R,?_⟩
  intro B
  obtain ⟨C,L,h⟩ := oneSide u s g B
  obtain ⟨D,M,k⟩ := oneSide u r g B
  exact ⟨C+D,L+M,fun N n Q q => Nat.le_trans (h N (by omega) Q q)
    (Nat.mul_le_mul_right _ (by omega)),fun N n Q q =>
    Nat.le_trans (k N (by omega) Q q) (Nat.mul_le_mul_right _ (by omega)),w⟩
#print axioms shared
end GuardPairDensity
