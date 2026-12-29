-- Lean 4.19 / 4.30.0-rc2. Independent of the density bridge.
import PortCross
namespace PortMinimum
open LastOdd CrossScale Clock24 FloorRoot PrimitiveRoots FloorUnion GateTest

def Min (a j u : Nat) := u%3≠0 ∧ Hits (2^j*a) u ∧
  ∀ y, y%3≠0 → Hits (2^j*a) y → u≤y

theorem unit {a : Nat} (u : a%3≠0) (j : Nat) : (2^j*a)%3≠0 := by
  induction j with
  | zero => simpa using u
  | succ j ih => rw [Nat.pow_succ',Nat.mul_assoc];omega

theorem existsMin {a : Nat} (u : a%3≠0) (j : Nat) : ∃ y, Min a j y := by
  obtain ⟨y,⟨p,q⟩,g⟩ := least (P:=fun z => z%3≠0 ∧ Hits (2^j*a) z)
    ⟨_,unit u j,0,rfl⟩
  exact ⟨y,p,q,fun w l e => g w ⟨l,e⟩⟩

theorem base {a j u : Nat} (m : Min a j u) : StableBasin.Base a u := by
  refine ⟨PortCross.forward m.2.1 ⟨j,PrimitiveRoots.halve _ _⟩,m.1,?_⟩
  exact fun y i p e => m.2.2 _ p (PortCross.forward ⟨i,e⟩ m.2.1)

theorem mono {a j k u v : Nat} (m : Min a j u) (n : Min a k v) (h : j≤k) : u≤v := by
  apply m.2.2 v n.1
  apply PortCross.forward n.2.1
  exact ⟨k-j,by rw [show 2^k*a=2^(k-j)*(2^j*a) by
    rw [← Nat.mul_assoc,← Nat.pow_add,Nat.sub_add_cancel h],PrimitiveRoots.halve]⟩

theorem jump {a j u v : Nat} (m : Min a j u) (n : Min a (j+1) v)
    (e : u<v) : u=2^j*a ∨ ∃ b, Port a j b ∧ Hits b u := by
  obtain ⟨s,h⟩ := m.2.1
  cases s with
  | zero => exact .inl h
  | succ s =>
    rw [run] at h
    by_cases o : run u s%2=1
    · right
      exact ⟨_,⟨o,GateTest.unit u s m.1,by simp [T,o] at h;omega⟩,s,rfl⟩
    · have z : Hits (2^(j+1)*a) u := ⟨s,by
        rw [Nat.pow_succ',Nat.mul_assoc];unfold T at h;split at h <;> omega⟩
      exact False.elim (Nat.not_lt_of_ge (n.2.2 u m.1 z) e)

theorem portBound {a j u b : Nat} (m : Min a j u) (p : Port a j b) :
    3*u+1≤2*(2^j*a) := by
  have x := m.2.2 b p.2.1 ⟨1,step p⟩
  have := p.2.2
  omega

theorem escapes {a : Nat} (f : Free a) (B : Nat) :
    ∃ K, ∀ j>K, ∀ u, Min a j u → B<u := by
  have h (x : Nat) : ∃ b, ∀ t, run x t=a → t≤b := by
    by_cases p : Hits a x
    · obtain ⟨i,w⟩ := p
      exact ⟨i,fun t g => Nat.le_of_eq (uniqueTime f g w)⟩
    · exact ⟨0,fun t g => False.elim (p ⟨t,g⟩)⟩
  obtain ⟨K,y⟩ := PairTrace.bound (fun x t => run x t=a) h B
  refine ⟨K,?_⟩
  intro j l u p
  apply Nat.lt_of_not_ge
  intro e
  obtain ⟨r,v⟩ := p.2.1
  have := y u e (r+j) (by rw [shifted,v,PrimitiveRoots.halve])
  omega
#print axioms jump
#print axioms escapes
end PortMinimum

namespace PortMinimum
open LastOdd CrossScale Clock24 FloorRoot PrimitiveRoots

theorem exactJump {a j u v : Nat} (f : Free a) (m : Min a j u) (n : Min a (j+1) v) :
    u<v ↔ u=2^j*a ∨ ∃ b, Port a j b ∧ Hits b u := by
  refine ⟨jump m n,?_⟩
  intro p
  have le := mono m n (by omega)
  apply Nat.lt_of_le_of_ne le
  intro e
  subst v
  obtain ⟨r,g⟩ := n.2.1
  have l : run u (r+(j+1))=a := by rw [shifted,g,PrimitiveRoots.halve]
  rcases p with t|⟨b,q,i,h⟩
  · have d := uniqueTime f l (show run u j=a by rw [t,PrimitiveRoots.halve])
    omega
  · have d := uniqueTime f l (show run u (i+(1+j))=a by rw [shifted,h,hit q])
    rw [show r=i by omega,h,Nat.pow_succ',Nat.mul_assoc] at g
    have := q.1
    omega

theorem plateau {a j u v : Nat} (m : Min a j u) (n : Min a (j+1) v)
    (small : u<2^j*a) (e : (2^j*a)%9≠2) (h : (2^j*a)%9≠8) : u=v := by
  have y := mono m n (by omega)
  by_cases t : u<v
  · rcases jump m n t with p|⟨b,p,_⟩
    · omega
    · rcases (valid a j).mp ⟨b,p⟩ with s|s <;> omega
  · omega
#print axioms exactJump
#print axioms plateau
end PortMinimum
