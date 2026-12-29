import PortTable
import PortCross
import Proofs.LateBasin

namespace HighPorts
open LastOdd PairTrace CrossScale Clock24 LateBasin

theorem high {a : Nat} (u : a%3=1 ∨ a%9=5) (H : Nat) :
    ∃ j k b c, j<k ∧ Port a j b ∧ Port a k c ∧ H<2^j*a := by
  obtain ⟨r,w,_,p⟩ := PortTable.witness u
  have row := (PortTable.table u r).mp ⟨w,p⟩
  have next (n : Nat) : ∃ b, Port a (r+6*n) b := by
    apply (PortTable.table u _).mpr
    unfold PortTable.Row
    simp only [Nat.add_mul_mod_self_left]
    exact row
  obtain ⟨b,q⟩ := next H
  obtain ⟨c,v⟩ := next (H+1)
  refine ⟨_,_,b,c,?_,q,v,?_⟩
  · omega
  · exact Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (show H≤r+6*H by omega)
      Nat.lt_two_pow_self) (Nat.le_mul_of_pos_right _ (by omega))

def Late (z d e x y : Nat) :=
  ∃ s t, First x y s ∧ First y x t ∧ run x s=z ∧ run y t=z ∧ 3*d<s ∧ 3*e<t

theorem cross {a j k b c d e M N i v : Nat} {U V : Nat → Nat}
    (f : Free a) (l : j<k) (p : Port a j b) (q : Port a k c)
    (h : Good b (2^j*a) d M U i) (g : Good c (2^j*a) e N V v) :
    Late (2^j*a) d e (2^d+i) (2^e+v) := by
  obtain ⟨n,m,_,_,s,t,r,w⟩ := PortCross.sources f l p q h.1 g.1
  exact ⟨n-j,m-j,s,t,r,w,h.2.2 _ r,g.2.2 _ w⟩

end HighPorts
