-- Lean 4.19.0 / 4.30.0-rc2. LastOdd (uses j halvings AFTER the odd shortcut).
import LastOdd
namespace PortTable
open LastOdd FloorRoot StableEntry StableBasin CrossScale Clock24 GateTest PrimitiveRoots

theorem residues (j : Nat) : 2^j%9=2^(j%6)%9 := by
  have h (k : Nat) : 2^(6*k)%9=1 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Nat.mul_succ,Nat.pow_add,Nat.mul_mod,ih]
  conv => lhs; rw [← Nat.mod_add_div j 6,Nat.pow_add,Nat.mul_mod,h]
  simp

def Row (a j : Nat) :=
  (a%9=1 ∧ (j%6=1 ∨ j%6=3)) ∨
  (a%9=4 ∧ (j%6=1 ∨ j%6=5)) ∨
  (a%9=7 ∧ (j%6=3 ∨ j%6=5)) ∨
  (a%9=5 ∧ (j%6=2 ∨ j%6=4))

theorem table {a : Nat} (u : a%3=1 ∨ a%9=5) (j : Nat) :
    (∃ b, Port a j b) ↔ Row a j := by
  rw [valid,Nat.mul_mod,residues]
  unfold Row
  have s : j%6=0 ∨ j%6=1 ∨ j%6=2 ∨ j%6=3 ∨ j%6=4 ∨ j%6=5 := by omega
  have v : a%9=1 ∨ a%9=4 ∨ a%9=7 ∨ a%9=5 := by omega
  rcases s with p|p|p|p|p|p <;> rcases v with t|t|t|t <;> rw [p,t] <;> decide

-- j=1 is the self-port for root 1. At j=2 or 5 there is no unit port there.
def Exceptional (j : Nat) := j=1 ∨ j=2 ∨ j=5

theorem ordinary {j x n b : Nat} (h : At 1 x n j b) (u : Exceptional j) :
    ∃ t<n, run x t=1 := by
  obtain ⟨p,t,e,r⟩ := h
  have c := (table (a:=1) (by decide) j).mp ⟨b,p⟩
  have l : j=1 := by unfold Row at c;unfold Exceptional at u;omega
  have k := p.2.2
  rw [l] at k
  exact ⟨t,by omega,by rw [e];omega⟩

theorem witness {a : Nat} (u : a%3=1 ∨ a%9=5) :
    ∃ j b, Exceptional j ∧ Port a j b := by
  by_cases e : a%9=5
  · obtain ⟨b,g⟩ := (table u 2).mpr (.inr (.inr (.inr ⟨e,.inl rfl⟩)))
    exact ⟨2,b,.inr (.inl rfl),g⟩
  by_cases l : a%9=7
  · obtain ⟨b,g⟩ := (table u 5).mpr (.inr (.inr (.inl ⟨l,.inr rfl⟩)))
    exact ⟨5,b,.inr (.inr rfl),g⟩
  obtain ⟨b,g⟩ := (table u 1).mpr (by unfold Row;omega)
  exact ⟨1,b,.inl rfl,g⟩

theorem attach {a j b x : Nat} (f : Free a) (p : Port a j b) (h : Hits b x)
    (g : Guard a x) :
    ∃ n, At a x n j b ∧ First a x n ∧
      (∀ t<n, run x t≠a) ∧ (∀ l≤j, run x (n-l)=2^l*a) := by
  obtain ⟨n,e⟩ := lift p h
  obtain ⟨y,r⟩ := path e
  refine ⟨n,e,⟨⟨⟨0,y.symm⟩,g n⟩,?_⟩,fun t l w => Nat.ne_of_lt l (uniqueTime f w y),r⟩
  intro t l w
  obtain ⟨s,z⟩ := w.1
  exact f (s+(n-t)) (by omega) (by rw [shifted,z,← shifted,Nat.add_sub_of_le (by omega),y])

theorem primitive {a j b x : Nat} (m : Minimum a) (f : Free a)
    (p : Port a j b) (q : Base b x) :
    Base a x ∧ ¬Hits b a ∧ ∃ n, At a x n j b ∧ First a x n ∧
      (∀ t<n, run x t≠a) ∧ (∀ l≤j, run x (n-l)=2^l*a) := by
  obtain ⟨n,e⟩ := lift p q.1
  have r : Hits a x := ⟨n,(path e).1⟩
  exact ⟨⟨r,q.2⟩,off f p,attach f p q.1 (protect m r)⟩
#print axioms table
#print axioms ordinary
#print axioms witness
#print axioms primitive
end PortTable
