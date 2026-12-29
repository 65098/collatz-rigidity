-- Lean 4.30.0-rc2. Actual equal landing joins between two independent kept tables.
import ForestLateTable
namespace GuardLinkScale
open GuardDualTable GuardDualStrip GuardDualOrder GuardDualSlope GuardDualHalf GuardDualShift
open ForestLateTable Finset Classical
noncomputable section
variable {n : ℕ} {S U : Finset ℕ} {F G : ℕ → Data n}
abbrev Col (n : ℕ) := Fin (n+1)
structure Anchor (n : ℕ) where
  r : Col n
  s : Col n
  side : Bool

def join (S U : Finset ℕ) (F G : ℕ → Data n) (A : Anchor n) :=
  (S ×ˢ U).filter fun i => out (F i.1) A.r A.side=out (G i.2) A.s A.side
variable {A : Anchor n} {i k : ℕ × ℕ}
theorem mem (u : i∈join S U F G A) :
    i.1∈S ∧ i.2∈U ∧ out (F i.1) A.r A.side=out (G i.2) A.s A.side := by
  obtain ⟨t,h⟩ := mem_filter.mp u
  exact ⟨(mem_product.mp t).1,(mem_product.mp t).2,h⟩

theorem mono (g : Ordered S F) {i k} (u : i∈S) (v : k∈S) (j : Col n) (b : Bool) :
    low (F i)<low (F k) ↔ out (F i) j b<out (F k) j b := by
  have d {i k} (u : i∈S) (v : k∈S) (e : low (F i)<low (F k)) : out (F i) j b<out (F k) j b := by
    have z := (g.2.2 i u k v e j j b b).1
    unfold sep at z;omega
  refine ⟨d u v,fun e => ?_⟩
  rcases lt_trichotomy (low (F i)) (low (F k)) with h|h|h
  · exact h
  · exact (e.ne (congrArg (fun t => out (F t) j b) (distinct g.1 u v h))).elim
  exact (e.not_ge (d v u h).le).elim
theorem align (f : Ordered S F) (g : Ordered U G)
    (u : i∈join S U F G A) (v : k∈join S U F G A) :
    low (F i.1)<low (F k.1) ↔ low (G i.2)<low (G k.2) := by
  obtain ⟨a,b,c⟩ := mem u
  obtain ⟨x,y,z⟩ := mem v
  rw [mono f a x A.r A.side,mono g b y A.s A.side,c,z]
theorem inject (f : Ordered S F) (g : Ordered U G)
    (u : i∈join S U F G A) (v : k∈join S U F G A) (e : low (F i.1)=low (F k.1)) : i=k := by
  have h : low (G i.2)=low (G k.2) := by
    have := align f g u v
    have := align f g v u
    omega
  exact Prod.ext (distinct f.1 (mem u).1 (mem v).1 e)
    (distinct g.1 (mem u).2.1 (mem v).2.1 h)

def Offset (A : Anchor n) (j l : Col n) (d : ℕ) (X Y : Data n) :=
  X.h A.r+Y.h l+d≤X.h j+Y.h A.s
theorem move (f : Ordered S F) (g : Ordered U G)
    (u : i∈join S U F G A) (v : k∈join S U F G A)
    {j l : Col n} {d} (e : Offset A j l d (F i.1) (G i.2)) :
    Offset A j l d (F k.1) (G k.2) := by
  have a := f.1.1.2.1 _ (mem u).1 _ (mem v).1
  have b := g.1.1.2.1 _ (mem u).2.1 _ (mem v).2.1
  unfold Offset at *
  rwa [← (a A.r).1,← (a j).1,← (b A.s).1,← (b l).1]

theorem across (f : Ordered S F) (g : Ordered U G)
    (u : i∈join S U F G A) (v : k∈join S U F G A)
    (e : low (F i.1)<low (F k.1)) {j l : Col n} {d}
    (w : Offset A j l d (F k.1) (G k.2)) (b c : Bool) :
    2^d*sep (F i.1) (F k.1) j b≤576*sep (G i.2) (G k.2) l c := by
  obtain ⟨a,h,q⟩ := mem u
  obtain ⟨x,y,z⟩ := mem v
  have P := (f.2.2 _ a _ x e j A.r b A.side).2
  have Q := (g.2.2 _ h _ y ((align f g u v).mp e) A.s l A.side c).2
  have t : sep (F i.1) (F k.1) A.r A.side=sep (G i.2) (G k.2) A.s A.side := by
    rw [sep,sep,q,z]
  rw [t] at P
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos ((F k.1).h A.r+(G k.2).h l))
  rw [← mul_assoc,← pow_add]
  apply (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<2) w)).trans
  rw [pow_add,pow_add]
  linarith only [Nat.mul_le_mul_left (2^(G k.2).h A.s) P,Nat.mul_le_mul_left (2^(F k.1).h A.r) Q]
#print axioms across
end
end GuardLinkScale
