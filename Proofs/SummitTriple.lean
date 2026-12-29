import Proofs.SummitPacking
import FloorRoot

namespace SummitTripleGeneral
open CrossScale Clock24 FloorRoot

/-- The first gap exceeds d, so one period already suffices to
recover the two later summits from their equal d-step images. -/
theorem earliest {a d n m k i j l : Nat} (hn : 2*d≤n) (hm : 2*d≤m) (hk : 2*d≤k)
    (nm : n≠m) (nk : n≠k) (mk : m≠k)
    (p : run (3^n-1) d=run (3^m-1) d) (q : run (3^m-1) d=run (3^k-1) d)
    (x : run a i=3^n-1) (y : run a j=3^m-1) (z : run a l=3^k-1)
    (u : i≤j) (v : i≤l) : False := by
  have s : i+d<j := Nat.lt_of_not_ge fun b =>
    nm (SummitPacking.window hn hm (Nat.le_refl i) (by omega) u b x y).2
  have t : i+d<l := Nat.lt_of_not_ge fun b =>
    nk (SummitPacking.window hn hk (Nat.le_refl i) (by omega) v b x z).2
  have rep : run a (i+d)=run a (j+d) := by rw [shifted,shifted a j,x,y,p]
  have period (r : Nat) (h : i+d≤r) : run a (r+(j-i))=run a r := by
    rw [show r+(j-i)=j+d+(r-(i+d)) by omega,shifted,← rep,← shifted,Nat.add_sub_of_le h]
  have w : run a (j+d)=run a (l+d) := by rw [shifted,shifted a l,y,z,q]
  have eq : run a j=run a l := by
    rw [← period j (by omega),← period l (by omega),
      show j+(j-i)=j+d+(j-i-d) by omega,show l+(j-i)=l+d+(j-i-d) by omega,
      shifted,w,← shifted,show l+d+(j-i-d)=l+(j-i) by omega]
  exact mk (SummitPacking.window hm hk (Nat.le_refl j) (by omega)
    (Nat.le_refl j) (by omega) y (eq.trans z)).2

theorem impossible {a d n m k : Nat} (hn : 2*d≤n) (hm : 2*d≤m) (hk : 2*d≤k)
    (nm : n≠m) (nk : n≠k) (mk : m≠k)
    (p : run (3^n-1) d=run (3^m-1) d) (q : run (3^m-1) d=run (3^k-1) d)
    (x : Hits (3^n-1) a) (y : Hits (3^m-1) a) (z : Hits (3^k-1) a) : False := by
  obtain ⟨i,b⟩ := x
  obtain ⟨j,c⟩ := y
  obtain ⟨l,e⟩ := z
  by_cases h : i≤j ∧ i≤l
  · exact earliest hn hm hk nm nk mk p q b c e h.1 h.2
  by_cases g : j≤i ∧ j≤l
  · exact earliest hm hn hk nm.symm mk nk p.symm (p.trans q) c b e g.1 g.2
  exact earliest hk hm hn mk.symm nk.symm nm.symm q.symm p.symm e c b (by omega) (by omega)

end SummitTripleGeneral
