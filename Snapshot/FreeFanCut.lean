-- Lean 4.19 / 4.30-rc2. No density assumptions.
import SpineFan
namespace FreeFanCut
open CrossScale Clock24 FloorRoot PrimitiveRoots PortMinimum StableEntry SpineFan
open FloorUnion GateTest LastOdd WordCover Classical

def Pool (a B x : Nat) := Hits a x ∧ Guard a x ∧ HighMinimum a B x

theorem reduce {a B x : Nat} (m : Minimum a) (f : Free a) (h : a≤B) (v : Hits a x) :
    HighMinimum a B x ↔ ∃ j u, Min a j u ∧ Hits (2^j*a) x ∧
    ((x%3≠0 ∧ B<u) ∨ 3*B+1<2*u) := by
  constructor
  · rintro ⟨z,j,u,⟨t,e⟩,q,⟨n,b⟩,w⟩
    obtain ⟨i,r⟩ := v
    have g := protect m (show Hits a a from ⟨0,rfl⟩)
    have l : a≤z := g t z 0 (by rw [← e];exact GateTest.unit a t m.2.1) e.symm
    have k : n<i := by
      apply Nat.lt_of_not_ge
      intro s
      have y := q.2.2 a m.2.1 ⟨n-i,by rw [← r,← shifted,Nat.add_sub_of_le s,b]⟩
      omega
    have d : z=a := by
      by_cases c : i≤n+j
      · have f : 2^(j-(i-n))*z=a := by
          have r0 : run (2^j*z) (i-n)=a := by rw [← b,← shifted,Nat.add_sub_of_le (by omega),r]
          rw [show 2^j*z=2^(i-n)*(2^(j-(i-n))*z) by rw [← Nat.mul_assoc,← Nat.pow_add,
            Nat.add_sub_of_le (by omega)],PrimitiveRoots.halve] at r0
          exact r0
        have s := Nat.mul_le_mul_right z (show 1≤2^(j-(i-n)) from Nat.pow_pos (by decide))
        rw [Nat.one_mul,f] at s;omega
      · have s : run x (n+j)=z := by rw [shifted,b,PrimitiveRoots.halve]
        have y : run a (t+(i-(n+j)))=a := by
          rw [shifted,e,← s,← shifted,Nat.add_sub_of_le (by omega),r]
        exact (f _ (by omega) y).elim
    rw [d] at q b
    exact ⟨j,u,q,⟨n,b⟩,w⟩
  · rintro ⟨j,u,q,b,w⟩
    exact ⟨a,j,u,⟨0,rfl⟩,q,b,w⟩

theorem sandwich {a : Nat} (m : Minimum a) (f : Free a) :
    (∀ B, ∃ j, ∀ x, Hits (2^j*a) x → Pool a B x) ∧
    (∀ j, ∀ x, Pool a (2^j*a) x → Hits (2^j*a) x) := by
  constructor
  · intro B
    obtain ⟨K,h⟩ := escapes f (3*B+1)
    obtain ⟨u,p⟩ := existsMin m.2.1 (K+1)
    have := h _ (Nat.lt_succ_self K) u p
    refine ⟨K+1,?_⟩
    intro x e
    have v := PortCross.forward e (show Hits a (2^(K+1)*a) from ⟨_,PrimitiveRoots.halve _ _⟩)
    exact ⟨v,protect m v,a,K+1,u,⟨0,rfl⟩,p,e,.inr (by omega)⟩
  · intro j x v
    have l := Nat.mul_le_mul_right a (show 1≤2^j from Nat.pow_pos (by decide))
    rw [Nat.one_mul] at l
    obtain ⟨i,u,p,b,w⟩ := (reduce m f l v.1).mp v.2.2
    have d : j≤i := by
      apply Nat.le_of_not_gt
      intro k
      have t := p.2.2 _ (PortMinimum.unit m.2.1 i) ⟨0,rfl⟩
      have s := Nat.mul_le_mul_right a (Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_lt k))
      omega
    exact PortCross.forward b ⟨i-j,by rw [show 2^i*a=2^(i-j)*(2^j*a) by
      rw [← Nat.mul_assoc,← Nat.pow_add,Nat.sub_add_cancel d],PrimitiveRoots.halve]⟩

def Small (P : Nat → Prop) := ∀ C L : Nat, ∃ N≥L,
    C*tally (fun i => P (N+i)) N < N

theorem sub {P Q : Nat → Prop} (u : ∀ x, P x → Q x) (v : Small Q) : Small P := by
  intro C L
  obtain ⟨N,b,h⟩ := v C L
  refine ⟨N,b,Nat.lt_of_le_of_lt (Nat.mul_le_mul_left C ?_) h⟩
  unfold tally
  apply HubVariance.mono
  intro i _
  by_cases e : P (N+i)
  · simp [bit,e,u _ e]
  · simp [bit,e]

theorem fixed {a : Nat} (m : Minimum a) (f : Free a) :
    (∃ B, Small (Pool a B)) ↔ ∃ j, Small (Hits (2^j*a)) := by
  constructor
  · rintro ⟨B,h⟩
    obtain ⟨j,g⟩ := (sandwich m f).1 B
    exact ⟨j,sub g h⟩
  · rintro ⟨j,h⟩
    exact ⟨_,sub ((sandwich m f).2 j) h⟩
#print axioms reduce
#print axioms sandwich
#print axioms fixed
end FreeFanCut
