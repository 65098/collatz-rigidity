-- Lean 4.19 / 4.30.0-rc2. A whole upper tail charges one landing label.
import MinCount
import ResidueBranch
namespace MinLanding
open MinCount CrossScale Clock24 GateTest FloorRoot PortMinimum PrimitiveRoots
open FloorVisits ResidueBranch Classical OddCharge WordCover LastOdd

-- Powers of two descend exactly, stopping at the prescribed height.
theorem descend {a j l : Nat} (pos : 0<a) (le : l≤j) :
    Landing (2^l*a) (2^j*a) (2^l*a) (j-l) := by
  have val (i : Nat) (h : i≤j) : run (2^j*a) i=2^(j-i)*a := by
    rw [show 2^j*a=2^i*(2^(j-i)*a) by
      rw [← Nat.mul_assoc,← Nat.pow_add,Nat.add_sub_of_le h],PrimitiveRoots.halve]
  refine ⟨by rw [val _ (by omega),Nat.sub_sub_self le],Nat.le_refl _,?_⟩
  intro i r
  rw [val _ (by omega)]
  apply Nat.mul_lt_mul_of_pos_right _ pos
  have h := Nat.pow_le_pow_right (by decide : 0<2) (show l+1≤j-i by omega)
  rw [Nat.pow_succ] at h
  have : 0<2^l := Nat.pow_pos (by decide)
  omega

theorem landing {a j l u x : Nat} (m : Min a j u) (pos : 0<a)
    (le : l≤j) (small : 2^l*a<u) (h : Hits (2^j*a) x)
    (unitX : x%3≠0 ∨ 2*(2^l*a)<u) : Tag (2^l*a) (2^l*a) x := by
  obtain ⟨n,e⟩ := h
  have high (i : Nat) (b : i<n) : 2^l*a<run x i := by
    rcases unitX with o|o
    · exact Nat.lt_of_lt_of_le small (MinCount.floor m o e (Nat.le_of_lt b))
    have eq : run (run x i) (n-i)=2^j*a := by
      rw [← shifted,Nat.add_sub_of_le (by omega),e]
    have y {v t : Nat} (g : run v t=2^j*a) : u≤2*v := by
      induction t generalizing v with
      | zero =>
        have w := m.2.2 (2^j*a) (by
          obtain ⟨r,z⟩ := m.2.1
          have h0 := GateTest.unit u r m.1
          rwa [z] at h0) ⟨0,rfl⟩
        rw [run] at g;omega
      | succ t ih =>
        rw [Nat.add_comm,shifted] at g
        change run (T v) t=2^j*a at g
        by_cases z : v%2=0
        · have r := ih g
          simp [T,z] at r;omega
        · have w := m.2.2 (T v) (by simp [T,z];omega) ⟨t,g⟩
          simp [T,z] at w;omega
    have := y eq
    omega
  have y := descend pos le
  refine ⟨n+(j-l),⟨by rw [shifted,e,y.1],Nat.le_refl _,?_⟩⟩
  intro i b
  by_cases t : i<n
  · exact high _ t
  · have v := y.2.2 (i-n) (by omega)
    rwa [← e,← shifted,Nat.add_sub_of_le (by omega)] at v

theorem upperTail {a j l u x : Nat} (m : Min a j u) (pos : 0<a)
    (le : l≤j) (small : 2^l*a<u) (unitX : x%3≠0 ∨ 2*(2^l*a)<u)
    (h : ∃ k, j≤k ∧ Hits (2^k*a) x) : Tag (2^l*a) (2^l*a) x := by
  obtain ⟨k,g,e⟩ := h
  exact landing m pos le small (PortCross.forward e ⟨_,(descend pos g).1⟩) unitX

#print axioms descend
#print axioms landing
#print axioms upperTail
end MinLanding
