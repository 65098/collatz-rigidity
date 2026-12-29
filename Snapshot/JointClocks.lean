-- Lean 4.19.0. Requires JointDelay, InverseExit.lowUnique.
import JointDelay
namespace JointClocks
open JointDelay MobileTail MobileSuffix PrimitiveRoots GateTest CrossScale Clock24
open FloorVisits OddCharge WordCover FloorRoot ChargeLanding InverseExit Classical

def Record (a J z u R : Nat) :=
  Primitive u ∧ u≤z ∧ Landing a u a R ∧
  ∃ s n, s<9*J ∧ run u s=z ∧ Landing a z a n ∧ R=s+n

theorem build {D h J k T i j z r a n : Nat}
    (ok : ¬Loss D h J k T i) (hi : j<D) (low : h≤j)
    (p : Landing (2^j) (2^D+i) z r) (time : r≤T) (root : Minimum a)
    (unit : z%3≠0) (high : 2^(9*J)*a<z) (l : Landing a z a n) :
    ∃ u R, Record a J z u R := by
  have b {y s : Nat} (v : y≤z) (e : run y s=z) : s<9*J := by
    have w : y<2^(j+1) := by
      have := p.2.1
      have : 0<2^j := Nat.pow_pos (by decide)
      rw [Nat.pow_succ];omega
    exact Nat.lt_of_not_ge fun g => ok ⟨j,hi,low,.inr ⟨z,⟨r,time,p⟩,y,w,s,g,e⟩⟩
  obtain ⟨u,s,d,v,_,e,_,f,_⟩ := primitiveClock root unit high l rfl
    (fun _ g _ w => Nat.le_of_lt (b g w))
  exact ⟨u,s+n,d,v,f,s,n,b v e,e,l,rfl⟩

theorem compare {D h J k T i j b z v r t p a u w R S : Nat}
    (ok : ¬Loss D h J k T i) (hi : j<D) (low : h≤b)
    (m : 3*J≤p) (n : p≤k) (gap : b+3*p+11≤j)
    (c : Landing (2^j) (2^D+i) z r) (q : Landing (2^b) (2^D+i) v t) (time : t≤T)
    (left : Record a J z u R) (right : Record a J v w S)
    (az : a<z) (av : a<v) :
    w<u ∧ S+9*p<R+9*J ∧ odds w S+4*p<odds u R+9*J := by
  obtain ⟨d,o,lower,_⟩ := joint ok hi low m n gap c q time
  obtain ⟨_,uz,_,e,f,es,eu,fl,rfl⟩ := left
  obtain ⟨_,wv,_,g,l,gs,gw,ll,rfl⟩ := right
  have a0 := (lower _ uz _ eu).2
  have join {x j z r f : Nat} (h : Landing (2^j) x z r) (a0 : a<z)
      (l : Landing a z a f) : Landing a x a (r+f) := by
    refine ⟨by rw [shifted,h.1,l.1],Nat.le_refl _,?_⟩
    intro y b
    by_cases a1 : y<r
    · exact Nat.lt_trans a0 (Nat.lt_of_le_of_lt h.2.1 (h.2.2 y a1))
    · have u := l.2.2 (y-r) (by omega)
      rwa [← h.1,← shifted,Nat.add_sub_of_le (by omega)] at u
  have a1 := (lowUnique (join c az fl) (join q av ll)).1
  have a2 := congrArg (odds (2^D+i)) a1
  change odds (2^D+i) (r+f)=odds (2^D+i) (t+l) at a2
  rw [splitOdds,splitOdds (2^D+i) t,c.1,q.1] at a2
  have small := Competition.oddsBound w g
  rw [splitOdds,splitOdds u e,gw,eu]
  omega
#print axioms build
#print axioms compare
end JointClocks
