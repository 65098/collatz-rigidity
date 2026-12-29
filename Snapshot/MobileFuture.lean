-- Lean 4.19.0. Uses the core FloorRoot interface, not external density axioms.
import FloorRoot
namespace MobileFuture
open Clock24 CrossScale FloorRoot GateTest WordCover

def Barrier (a z : Nat) : Prop :=
  ∀ u, 0<u → u%3≠0 → ∀ i j, run u i=run z j → a≤u

theorem allOffsets {a x : Nat} (m : Minimum a) (h : Hits a x) (t : Nat) :
    Barrier a (run x t) := by
  intro u p g i j e
  apply m.2.2.2 u p g
  intro v
  have r := (reach u i).mp v
  rw [e,← shifted] at r
  have b := (reach x (t+j)).mpr r
  obtain ⟨k,l⟩ := h
  have w := (reach x k).mp b
  rw [l] at w
  exact m.2.2.1 w

theorem tail {a z : Nat} (b : Barrier a z) (n : Nat) : Barrier a (run z n) := by
  intro u p g i j e
  exact b u p g i (n+j) (by rwa [shifted])

theorem sibling {a z : Nat} (b : Barrier a z) (lo : 1<z) (h : z%8=5)
    (hi : z<4*a+1) : z%24=13 := by
  by_cases g : (z/4)%3=0
  · omega
  have e : run (z/4) 1=run z 3 := by
    simp only [run,T]
    split <;> split <;> split <;> split <;> omega
  have := b (z/4) (by omega) g 1 3 e
  omega

theorem gate {a z : Nat} (b : Barrier a z) (lo : 1<z) (h : z%3=2)
    (hi : 2*z≤3*a) : z%9=5 := by
  by_cases g : ((2*z-1)/3)%3=0
  · omega
  have e : run ((2*z-1)/3) 1=run z 0 := by
    simp only [run,T]
    split <;> omega
  have := b ((2*z-1)/3) (by omega) g 1 0 e
  omega

-- A certified finite parity word can be transplanted to every lift.
-- Kernel: the difference between two starts gets 3^q times the lift.
theorem translate (x d n : Nat) :
    run (x+2^d*n) d=run x d+3^odds x d*n ∧ odds (x+2^d*n) d=odds x d := by
  induction d generalizing n with
  | zero => simp [run,odds]
  | succ d ih =>
    rw [Nat.pow_succ,Nat.mul_assoc]
    obtain ⟨r,k⟩ := ih (2*n)
    simp only [run,odds,r,k]
    unfold T
    rw [Nat.mul_left_comm (3^odds x d) 2]
    by_cases o : run x d%2=0
    · have u : (run x d + 2 * (3^odds x d*n))%2=0 := by omega
      simp [o,u]
      <;> omega
    · have u : (run x d + 2 * (3^odds x d*n))%2=1 := by omega
      have v : run x d%2=1 := by omega
      simp [v,u,Nat.pow_succ,show 3^odds x d * 3*n=3*(3^odds x d*n) by ac_rfl]
      <;> omega
end MobileFuture

namespace MobileFuture
open CrossScale Clock24 FloorRoot GateTest WordCover
-- A single meeting certificate excludes an arithmetic progression, with no
-- equality of clock differences or of odd counts required.
theorem progression {a z u i j n : Nat}
    (e : run u i=run z j) (p : 0<u) (g : u%3≠0)
    (b : Barrier a (z+2^j*(3^(odds u i)*(3*n)))) :
    a ≤ u+2^i*(3^(odds z j)*(3*n)) := by
  have id : 2^i*(3^(odds z j)*(3*n))=3*(2^i*3^(odds z j)*n) := by ac_rfl
  apply b _ (by omega) (by rw [id];omega) i j
  rw [(translate _ _ _).1,(translate _ _ _).1,e]
  ac_rfl

theorem cheaper {a z u i j n : Nat}
    (e : run u i=run z j) (p : 0<u) (g : u%3≠0)
    (b : Barrier a (z+2^j*(3^(odds u i-odds z j)*(3*n)))) :
    a ≤ u+2^i*(3^(odds z j-odds u i)*(3*n)) := by
  have id : 2^i*(3^(odds z j-odds u i)*(3*n))=3*(2^i*3^(odds z j-odds u i)*n) := by ac_rfl
  apply b _ (by omega) (by rw [id];omega) i j
  rw [(translate _ _ _).1,(translate _ _ _).1,e,← Nat.mul_assoc _ _ (3*n),← Nat.mul_assoc _ _ (3*n),
    ← Nat.pow_add,← Nat.pow_add,show odds u i+(odds z j-odds u i)=odds z j+(odds u i-odds z j) by omega]

theorem obstruct {a b z u i j n t : Nat}
    (m : Minimum a) (h : Hits a b) (e : run u i=run z j) (p : 0<u) (g : u%3≠0)
    (short : u+2^i*(3^(odds z j-odds u i)*(3*n)) < a) :
    run b t ≠ z+2^j*(3^(odds u i-odds z j)*(3*n)) := by
  intro l
  have r := allOffsets m h t
  rw [l] at r
  exact Nat.not_le_of_gt short (cheaper e p g r)

#print axioms sibling
#print axioms gate
#print axioms obstruct
end MobileFuture

namespace MobileFuture
open CrossScale Clock24 FloorRoot
theorem strip {a b z u i j n t R : Nat}
    (m : Minimum a) (h : Hits a b) (e : run u i=run z j) (p : 0<u) (g : u%3≠0)
    (short : R*u<z)
    (slope : R*(2^i*(3^(odds z j-odds u i)*3)) ≤ 2^j*(3^(odds u i-odds z j)*3))
    (hi : run b t≤R*a) :
    run b t ≠ z+2^j*(3^(odds u i-odds z j)*(3*n)) := by
  intro r
  apply obstruct (n:=n) (t:=t) m h e p g _ r
  apply Nat.lt_of_mul_lt_mul_left (a:=R)
  rw [Nat.mul_add,← Nat.mul_assoc _ 3 n,← Nat.mul_assoc _ _ n,← Nat.mul_assoc R _ n]
  rw [r,← Nat.mul_assoc _ 3 n,← Nat.mul_assoc _ _ n] at hi
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_of_lt_of_le short (Nat.mul_le_mul_right n slope)) hi

theorem exclude73 {a b t : Nat} (m : Minimum a) (h : Hits a b)
    (hi : run b t≤2*a) (n : Nat) : run b t ≠ 73+384*n := by
  have e : run 31 1=run 73 7 := by decide
  have r := strip (n:=n) m h e (by decide) (by decide) (by decide : 2*31<73) (by decide) hi
  rw [← Nat.mul_assoc _ 3 n,← Nat.mul_assoc _ _ n] at r
  exact r
#print axioms strip
#print axioms exclude73
end MobileFuture
