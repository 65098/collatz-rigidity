-- Lean 4.19 / 4.30.0-rc2. Depends on TwinMinimum.
import TwinMinimum
namespace TwinCapacity
open CrossScale Clock24 FloorRoot GateTest PrimitiveRoots CycleArms StableEntry
open PortMinimum LastOdd TwinMinimum

def Small (b x : Nat) := ∃ j, Min b j x ∧ x<2^j*b

theorem comparable {r x y : Nat} (h : Hits x r) (g : Hits y r) :
    Hits y x ∨ Hits x y := by
  obtain ⟨i,e⟩ := h
  obtain ⟨j,f⟩ := g
  rcases Nat.le_total i j with l|l
  · exact .inl ⟨j-i,by rw [← e,← shifted,Nat.add_sub_of_le l,f]⟩
  · exact .inr ⟨i-j,by rw [← f,← shifted,Nat.add_sub_of_le l,e]⟩

theorem chain {b x y j k : Nat} (f : Free b) (m : Min b j x) (n : Min b k y)
    (l : j≤k) (s : x<2^j*b) (p : Hits x y) : x=y := by
  obtain ⟨i,e⟩ := p
  obtain ⟨t,u⟩ := n.2.1
  obtain ⟨r,v⟩ := m.2.1
  have q : i+(r+j)=t+k := uniqueTime f
    (show run y (i+(r+j))=b by rw [shifted,e,shifted,v,PrimitiveRoots.halve])
    (show run y (t+k)=b by rw [shifted,u,PrimitiveRoots.halve])
  have w : i≤t := by
    apply Nat.le_of_not_gt
    intro a
    have g : x=2^(k-(i-t))*b := by
      rw [← e,show i=t+(i-t) by omega,shifted,u]
      rw [show 2^k*b=2^(i-t)*(2^(k-(i-t))*b) by
        rw [← Nat.mul_assoc,← Nat.pow_add,Nat.add_sub_of_le (by omega)],PrimitiveRoots.halve]
      rw [Nat.add_sub_cancel_left]
    have d := Nat.mul_le_mul_right b (Nat.pow_le_pow_right (by decide : 0<2)
      (show j≤k-(i-t) by omega))
    omega
  exact Nat.le_antisymm (mono m n l) (n.2.2 x m.1
    ⟨t-i,by rw [← e,← shifted,Nat.add_sub_of_le w,u]⟩)

theorem same {b x y r : Nat} (f : Free b) (h : Small b x) (g : Small b y)
    (p : Hits x r) (q : Hits y r) : x=y := by
  obtain ⟨j,m,s⟩ := h
  obtain ⟨k,n,d⟩ := g
  rcases Nat.le_total j k with l|l
  · rcases comparable p q with c|c
    · exact Nat.le_antisymm (mono m n l) ((base n).2.2 x c.choose m.1 c.choose_spec)
    · exact chain f m n l s c
  · rcases comparable q p with c|c
    · exact Eq.symm (Nat.le_antisymm (mono n m l) ((base m).2.2 y c.choose n.1 c.choose_spec))
    · exact (chain f n m l d c).symm

def Pool (a x : Nat) := Small (2*T a) x ∨ Small (2*T (T a)) x

theorem unique {a t x y r : Nat} (m : Minimum a) (p : 0<t) (e : run a t=a)
    (h : Pool a x) (g : Pool a y) (b : Hits x r) (c : Hits y r) : x=y := by
  obtain ⟨s,d⟩ := sides m p e
  have no {u v : Nat} (l : Small (2*T a) u) (w : Small (2*T (T a)) v)
      (q : Hits u r) (z : Hits v r) : False := by
    obtain ⟨j,h,_⟩ := l
    obtain ⟨k,g,_⟩ := w
    obtain ⟨i1,f1⟩ := CycleArms.trans q (base h).1
    obtain ⟨o1,y1⟩ := CycleArms.trans z (base g).1
    have ne := Nat.ne_of_lt (StablePorts.adjacent m p e).1.2.2.2
    have F := CycleArms.entry f1 y1 s.2.2 d.2.2 (CycleArms.trans d.2.1 s.1)
      (CycleArms.trans s.2.1 d.1) ne
    exact F.2 0 (by omega) ⟨0,rfl⟩
  rcases h with h|h <;> rcases g with g|g
  · exact same (free s) h g b c
  · exact False.elim (no h g b c)
  · exact False.elim (no g h c b)
  · exact same (free d) h g b c
#print axioms unique
end TwinCapacity

namespace TwinCapacity
open CrossScale Clock24 FloorRoot PrimitiveRoots OddCharge WordCover Classical TwinMinimum
theorem budget {a t : Nat} (m : Minimum a) (p : 0<t) (e : run a t=a)
    (L N : Nat) (F : Nat → Nat) (P : Nat → Prop) :
    bill (fun x => tally (fun i => Pool a x ∧ P i ∧ Hits x (F i)) N) L ≤
    tally (fun i => P i ∧ Hits a (F i)) N := by
  unfold tally
  rw [TripleAverage.swap (fun x i => bit (Pool a x ∧ P i ∧ Hits x (F i)))]
  apply HubVariance.mono
  intro i _
  have h {x : Nat} (u : Pool a x) : Hits a x := by
    obtain ⟨s,d⟩ := sides m p e
    rcases u with ⟨j,b,_⟩|⟨j,b,_⟩
    · exact (atSide m s b).2.1.1
    · exact (atSide m d b).2.1.1
  apply FloorUnion.cover _ (fun _ x => Pool a x ∧ P i ∧ Hits x (F i))
  · rintro x _ ⟨q,g,w⟩
    have f : P i ∧ Hits a (F i) := ⟨g,PortCross.forward w (h q)⟩
    exact ⟨0,by simp [bit,f],q,g,w⟩
  · exact fun _ _ _ _ _ _ x y => unique m p e x.1 y.1 x.2.2 y.2.2
#print axioms budget
end TwinCapacity
