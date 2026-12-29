-- Lean 4.19 / 4.30-rc2. PortGap, MinLanding and FanActual.
import PortGap
import MinLanding
import FanActual
namespace HoleThreshold
open CrossScale Clock24 FloorRoot GateTest PortMinimum SpineFan TwinMinimum
open LastOdd PortGap PrimitiveRoots ResidueBranch

theorem away {a w j c : Nat} (s : Side a w) (p : Port (2*w) j c) :
    ¬Fan a c := by
  rintro ⟨z,i,h,e⟩
  have u : Hits (2*w) a := by
    cases i with
    | zero =>
      rw [Nat.pow_zero,Nat.one_mul] at e
      subst z
      exact PortCross.forward h ⟨_,hit p⟩
    | succ i =>
      rw [Nat.pow_succ',Nat.mul_assoc] at e
      have := p.1
      omega
  exact s.2.2 (PortCross.forward s.2.1 u)

theorem threshold {a w j c y x B : Nat} (s : Side a w) (p : Port (2*w) j c)
    (m : Min (2*w) j y) (r : Hits c x) :
    HighMinimum a B x ↔ ((x%3≠0 ∧ B<y) ∨ 3*B+1<2*y) := by
  obtain ⟨i,e⟩ := r
  constructor
  · rintro ⟨z,l,u,g,h,⟨n,b⟩,q⟩
    have t : i<n := by
      apply Nat.lt_of_not_ge
      intro v
      have k := SpineFan.forward (show Fan a (run x n) from ⟨z,l,g,b⟩) (i-n)
      rw [← shifted,Nat.add_sub_of_le v,e] at k
      exact away s p k
    have w0 : run x (i+1)=2^j*(2*w) := by rw [run,e,step p]
    have a0 : Hits (2^l*z) (2^j*(2*w)) :=
      ⟨n-(i+1),by rw [← w0,← shifted,Nat.add_sub_of_le t,b]⟩
    have := h.2.2 y m.1 (PortCross.forward m.2.1 a0)
    omega
  · intro q
    have eq : 2^(j+1)*w=2^j*(2*w) := by rw [Nat.pow_succ,Nat.mul_assoc]
    refine ⟨w,j+1,y,s.1,?_,⟨i+1,by rw [run,e,step p,eq]⟩,q⟩
    unfold PortMinimum.Min
    rw [eq];exact m

theorem cut {a t k d y x B : Nat} (m : Minimum a) (p : 0<t) (ret : run a t=a)
    (h : Cut a k d) (u : Min (2*T (T a)) (6*k-1) y) (v : Hits d x) :
    HighMinimum a B x ↔ ((x%3≠0 ∧ B<y) ∨ 3*B+1<2*y) := by
  obtain ⟨_,c,q,r,_⟩ := h
  exact threshold (sides m p ret).2 q u (PortCross.forward v r)

theorem highHole {a t : Nat} (m : Minimum a) (p : 0<t) (ret : run a t=a) (B : Nat) :
    ∃ d, Hole a d ∧ ∀ x, Hits d x → HighMinimum a B x := by
  obtain ⟨K,g⟩ := flee m p ret (3*B+1)
  have z := (StablePorts.adjacent m p ret).2.1
  have r := (StablePorts.adjacent m p ret).1.2.2.1
  let k := 3*(K+1)
  obtain ⟨d,h⟩ := progression m p ret k (by unfold k;omega) (by unfold k;omega)
  obtain ⟨y,u⟩ := existsMin (a:=2*T (T a)) (by omega) (6*k-1)
  have l := g _ (by unfold k;omega : K<6*k-1) y (.inr u)
  exact ⟨d,h.1,fun _ v => (cut m p ret h u v).mpr (.inr (by omega))⟩
#print axioms threshold
#print axioms cut
#print axioms highHole
end HoleThreshold

namespace HoleThreshold
open CrossScale Clock24 FloorRoot GateTest PortMinimum SpineFan TwinMinimum
open LastOdd PortGap PrimitiveRoots ResidueBranch

theorem nearby {a t : Nat} (m : Minimum a) (p : 0<t) (ret : run a t=a) (j : Nat) :
    ∃ k d, j≤6*k-1 ∧ 6*k-1≤j+11 ∧ Cut a k d ∧
      9*d<262144*(2^j*(2*T (T a))) ∧ Hits (2^j*(2*T (T a))) d := by
  have z := (StablePorts.adjacent m p ret).2.1
  let n := j/6+1
  have choose : ∃ k, n≤k ∧ k≤n+1 ∧ ((T a+3*k)%9=2 ∨ (T a+3*k)%9=8) := by
    by_cases e : (T a+3*n)%9=2 ∨ (T a+3*n)%9=8
    · exact ⟨n,by omega,by omega,e⟩
    exact ⟨n+1,by omega,by omega,by omega⟩
  obtain ⟨k,l,h,g⟩ := choose
  unfold n at l h
  have lo : j≤6*k-1 := by omega
  have hi : 6*k-1≤j+11 := by omega
  obtain ⟨d,u⟩ := progression m p ret k (by omega) g
  refine ⟨k,d,lo,hi,u,?_⟩
  obtain ⟨_,c,q,r,s⟩ := u
  have b := Nat.mul_le_mul_right (2*T (T a)) (Nat.pow_le_pow_right (by decide : 0<2) hi)
  rw [Nat.pow_add,Nat.mul_comm (2^j),Nat.mul_assoc] at b
  have := q.2.2
  have v := (StablePorts.adjacent m p ret).1.2.2.1
  exact ⟨by omega,PortCross.forward (PortCross.forward r ⟨1,step q⟩)
    ⟨_,(MinLanding.descend (by omega : 0<2*T (T a)) lo).1⟩⟩

theorem sandwich {a t j l y B : Nat} (m : Minimum a) (p : 0<t) (ret : run a t=a)
    (h : Min (2*T (T a)) j y) (low : l≤j) (b : B=2^l*(2*T (T a))) (small : 2*B<y) :
    ∃ d, Hole a d ∧ 9*d<262144*(2^j*(2*T (T a))) ∧
      Hits (2^j*(2*T (T a))) d ∧
      ∀ x, Hits (2^j*(2*T (T a))) x → HighMinimum a B x ∧ Tag B B x := by
  obtain ⟨k,d,_,_,q,w,r⟩ := nearby m p ret j
  refine ⟨d,q.1,w,r,?_⟩
  intro x v
  have z := (StablePorts.adjacent m p ret).1.2.2.1
  have e : 2^(j+1)*T (T a)=2^j*(2*T (T a)) := by rw [Nat.pow_succ,Nat.mul_assoc]
  have f : 0<B := by rw [b];exact Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)
  constructor
  · refine ⟨T (T a),j+1,y,(sides m p ret).2.1,?_,?_,.inr (by omega)⟩
    · unfold PortMinimum.Min;rw [e];exact h
    · rwa [e]
  · rw [b]
    exact MinLanding.landing h (by omega) low (by omega) v (.inr (by omega))
#print axioms nearby
#print axioms sandwich
end HoleThreshold

namespace HoleThreshold
open CrossScale Clock24 FloorRoot GateTest PortMinimum SpineFan TwinMinimum
open LastOdd PortGap PrimitiveRoots ResidueBranch TwinCapacity

-- If the source actually visits a strict minimum of ANY fan site, that
-- minimum is at most the cyclic root, including sites on other chains.
theorem bypass {a t k d x z j y : Nat} (m : Minimum a) (p : 0<t) (ret : run a t=a)
    (h : Cut a k d) (v : Hits d x) (r : Hits z a) (u : Min z j y) (small : y<2^j*z)
    (visit : Hits y x) : y≤a := by
  obtain ⟨hole,c,q,w,_⟩ := h
  obtain ⟨i,e⟩ := PortCross.forward v w
  obtain ⟨n,b⟩ := PortCross.forward visit u.2.1
  have lt : i<n := by
    apply Nat.lt_of_not_ge
    intro l
    have g := SpineFan.forward (show Fan a (run x n) from ⟨z,j,r,b⟩) (i-n)
    rw [← shifted,Nat.add_sub_of_le l,e] at g
    exact away (sides m p ret).2 q g
  have a1 : run x (i+1)=2^(6*k-1)*(2*T (T a)) := by rw [run,e,step q]
  let J := 6*k-1
  let s := n-(i+1)
  have e0 : run (2^J*(2*T (T a))) s=2^j*z := by
    unfold J s
    rw [← a1,← shifted,Nat.add_sub_of_le lt,b]
  by_cases l : s≤J
  · have g : 2^(J-s)*(2*T (T a))=2^j*z := by
      rw [← e0]
      conv => rhs;arg 1;rw [show 2^J*(2*T (T a))=2^s*(2^(J-s)*(2*T (T a))) by
        rw [← Nat.mul_assoc (2^s),← Nat.pow_add,Nat.add_sub_of_le l]]
      rw [PrimitiveRoots.halve]
    have m0 : Pool a y := .inr ⟨J-s,by unfold PortMinimum.Min;rw [g];exact u,by rwa [g]⟩
    exact False.elim (hole.2.2.2 x v y m0 visit)
  · have c0 : run (2^J*(2*T (T a))) (J+1)=T (T a) := by
      rw [run,PrimitiveRoots.halve];simp [T]
    apply u.2.2 a m.2.1
    apply PortCross.forward (sides m p ret).2.1
    exact ⟨s-(J+1),by rw [← c0,← shifted,Nat.add_sub_of_le (by omega),e0]⟩
#print axioms bypass
end HoleThreshold

namespace HoleThreshold
open CrossScale Clock24 FloorRoot GateTest PortMinimum SpineFan TwinMinimum
open LastOdd PortGap PrimitiveRoots

theorem fixed {a t k d x B : Nat} (m : Minimum a) (p : 0<t) (ret : run a t=a)
    (h : Cut a k d) (u : d≤B) (g : Hits d x) : ¬HighMinimum a B x := by
  obtain ⟨c,q,w,_⟩ := h.2
  have z := PortCross.forward w (show Hits (2^(6*k-1)*(2*T (T a))) c from ⟨1,step q⟩)
  have r := (StablePorts.adjacent m p ret).1.2.2.1
  obtain ⟨y,f⟩ := existsMin (a:=2*T (T a)) (by omega) (6*k-1)
  have := f.2.2 d h.1.2.1 z
  rw [cut m p ret h f g]
  omega

theorem coexist {a t : Nat} (m : Minimum a) (p : 0<t) (ret : run a t=a) (B : Nat) :
    ∃ d, Hole a d ∧ ∀ x, Hits d x →
      HighMinimum a B x ∧ ∀ z j y, Hits z a → Min z j y → y<2^j*z → Hits y x → y≤a := by
  obtain ⟨K,g⟩ := flee m p ret (3*B+1)
  have z := (StablePorts.adjacent m p ret).2.1
  have r := (StablePorts.adjacent m p ret).1.2.2.1
  let k := 3*(K+1)
  obtain ⟨d,h⟩ := progression m p ret k (by unfold k;omega) (by unfold k;omega)
  obtain ⟨y,u⟩ := existsMin (a:=2*T (T a)) (by omega) (6*k-1)
  have l := g _ (by unfold k;omega : K<6*k-1) y (.inr u)
  exact ⟨d,h.1,fun _ v => ⟨(cut m p ret h u v).mpr (.inr (by omega)),
    fun _ _ _ => bypass m p ret h v⟩⟩
#print axioms fixed
#print axioms coexist
end HoleThreshold
