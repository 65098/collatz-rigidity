-- Lean 4.19 and 4.30.0-rc2. HoleThreshold and Proofs.UnitLift.
import HoleThreshold
import Proofs.UnitLift
namespace SideSplit
open CrossScale Clock24 FloorRoot GateTest PortMinimum SpineFan TwinMinimum
open LastOdd PortGap PrimitiveRoots TwinCapacity HoleThreshold

def Strict (a x : Nat) := ∃ z j y, Hits z a ∧ Min z j y ∧
    y<2^j*z ∧ a<y ∧ Hits y x

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
theorem grid : ∀ r : Fin 27, r.val%3≠0 → ∃ j : Fin 18, (2^j.val*r.val)%27=26 := by
  intro r u
  have g : r.val=1 ∨ r.val=2 ∨ r.val=4 ∨ r.val=5 ∨ r.val=7 ∨ r.val=8 ∨ r.val=10 ∨ r.val=11 ∨ r.val=13 ∨ r.val=14 ∨ r.val=16 ∨ r.val=17 ∨ r.val=19 ∨ r.val=20 ∨ r.val=22 ∨ r.val=23 ∨ r.val=25 ∨ r.val=26 := by omega
  rcases g with e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e
  · exact ⟨⟨9,by decide⟩,by rw [e];decide⟩
  · exact ⟨⟨8,by decide⟩,by rw [e];decide⟩
  · exact ⟨⟨7,by decide⟩,by rw [e];decide⟩
  · exact ⟨⟨4,by decide⟩,by rw [e];decide⟩
  · exact ⟨⟨11,by decide⟩,by rw [e];decide⟩
  · exact ⟨⟨6,by decide⟩,by rw [e];decide⟩
  · exact ⟨⟨3,by decide⟩,by rw [e];decide⟩
  · exact ⟨⟨14,by decide⟩,by rw [e];decide⟩
  · exact ⟨⟨1,by decide⟩,by rw [e];decide⟩
  · exact ⟨⟨10,by decide⟩,by rw [e];decide⟩
  · exact ⟨⟨5,by decide⟩,by rw [e];decide⟩
  · exact ⟨⟨12,by decide⟩,by rw [e];decide⟩
  · exact ⟨⟨15,by decide⟩,by rw [e];decide⟩
  · exact ⟨⟨2,by decide⟩,by rw [e];decide⟩
  · exact ⟨⟨13,by decide⟩,by rw [e];decide⟩
  · exact ⟨⟨16,by decide⟩,by rw [e];decide⟩
  · exact ⟨⟨17,by decide⟩,by rw [e];decide⟩
  · exact ⟨⟨0,by decide⟩,by rw [e];decide⟩

theorem findLevel {b : Nat} (u : b%3≠0) (K : Nat) :
    ∃ J c, K≤J ∧ J<K+18 ∧ Port b J c ∧
      ∀ y, Min b J y → y<c := by
  have h := PortMinimum.unit u K
  have z : (2^K*b%27)%3≠0 := by omega
  obtain ⟨i,w⟩ := grid ⟨_,Nat.mod_lt (2^K*b) (by decide)⟩ z
  change (2^i.val*(2^K*b%27))%27=26 at w
  let J := i.val+K
  have g : (2^J*b)%27=26 := by
    unfold J
    rw [Nat.pow_add,Nat.mul_assoc,Nat.mul_mod]
    rw [Nat.mul_mod,Nat.mod_mod] at w
    exact w
  obtain ⟨c,p⟩ := (valid b J).mpr (.inr (by omega))
  have l := p.2.2
  obtain ⟨v,q⟩ := (valid c 0).mpr (.inr (by rw [Nat.pow_zero,Nat.one_mul];omega))
  refine ⟨J,c,by unfold J;omega,by unfold J;omega,p,?_⟩
  intro y f
  have a := f.2.2 v q.2.1 (PortCross.forward ⟨1,hit q⟩ ⟨1,step p⟩)
  have d := q.2.2
  rw [Nat.pow_zero,Nat.one_mul] at d
  omega

theorem bypassSide {a w J c x : Nat} (ua : a%3≠0) (side : Side a w)
    (q : Port (2*w) J c) (v : Hits c x) (h : ∀ y, Small (2*w) y → ¬Hits y x) :
    ¬Strict a x := by
  rintro ⟨z,j,y,r,u,small,large,visit⟩
  obtain ⟨i,e⟩ := v
  obtain ⟨n,b⟩ := PortCross.forward visit u.2.1
  have lt : i<n := by
    apply Nat.lt_of_not_ge
    intro l
    have g := SpineFan.forward (show Fan a (run x n) from ⟨z,j,r,b⟩) (i-n)
    rw [← shifted,Nat.add_sub_of_le l,e] at g
    exact away side q g
  have a1 : run x (i+1)=2^J*(2*w) := by rw [run,e,step q]
  let s := n-(i+1)
  have e0 : run (2^J*(2*w)) s=2^j*z := by
    unfold s
    rw [← a1,← shifted,Nat.add_sub_of_le lt,b]
  by_cases l : s≤J
  · have g : 2^(J-s)*(2*w)=2^j*z := by
      rw [← e0]
      conv => rhs;arg 1;rw [show 2^J*(2*w)=2^s*(2^(J-s)*(2*w)) by
        rw [← Nat.mul_assoc (2^s),← Nat.pow_add,Nat.add_sub_of_le l]]
      rw [PrimitiveRoots.halve]
    exact h y ⟨J-s,by unfold PortMinimum.Min;rw [g];exact u,by rwa [g]⟩ visit
  · have c0 : run (2^J*(2*w)) (J+1)=w := by
      rw [run,PrimitiveRoots.halve];simp [T]
    apply Nat.not_lt_of_ge _ large
    apply u.2.2 a ua
    apply PortCross.forward side.1
    exact ⟨s-(J+1),by rw [← c0,← shifted,Nat.add_sub_of_le (by omega),e0]⟩
#print axioms findLevel

def Witness (a B W b : Nat) (Q : Nat → Prop) := b%2=1 ∧ b%3≠0 ∧
    ∀ x, Hits b x → Hits a x ∧ Hits W x ∧ HighMinimum a B x ∧ Q x

theorem fork {a w : Nat} (ua : a%3≠0) (side : Side a w) (B : Nat) :
    ∃ J y b d, Min (2*w) J y ∧ a<y ∧ 3*B+1<2*y ∧ y<2^J*(2*w) ∧
    Witness a B (2^J*(2*w)) b (Strict a) ∧
    Witness a B (2^J*(2*w)) d (fun x => ¬Strict a x) := by
  have f := free side
  have ub : (2*w)%3≠0 := by
    obtain ⟨i,e⟩ := side.1
    have g := GateTest.unit a i ua
    rw [e] at g;omega
  obtain ⟨K,l⟩ := escapes f (a+3*B+1)
  obtain ⟨J,c,h,_,q,r⟩ := findLevel ub (K+1)
  obtain ⟨y,g⟩ := existsMin ub J
  have big := l J h y g
  have sm := r y g
  have w0 := q.2.2
  have alt : ∃ d, d%2=1 ∧ d%3≠0 ∧ Hits c d ∧
      (Hits c y → ∀ x, Hits d x → ¬Hits y x) := by
    by_cases p : Hits c y
    · obtain ⟨i,d,_,t,v⟩ := avoid (freeParent f q) q.2.1 g.1 sm p
      exact ⟨d,t.1,t.2.1,⟨_,hit t⟩,fun _ => v⟩
    · exact ⟨c,q.1,q.2.1,⟨0,rfl⟩,fun b => False.elim (p b)⟩
  obtain ⟨d,o,u,v,n⟩ := alt
  obtain ⟨b,bo,bu,be⟩ := UnitLift.lift _ g.1
  have eq : 2^(J+1)*w=2^J*(2*w) := by rw [Nat.pow_succ,Nat.mul_assoc]
  have y0 : Min w (J+1) y := by unfold PortMinimum.Min;rw [eq];exact g
  have both {x : Nat} (p : Hits (2^J*(2*w)) x) :
      Hits a x ∧ HighMinimum a B x := by
    rw [← eq] at p
    exact ⟨PortCross.forward (PortCross.forward p ⟨_,PrimitiveRoots.halve _ _⟩) side.2.1,
      w,J+1,y,side.1,y0,p,.inr (by omega)⟩
  refine ⟨J,y,b,d,g,by omega,by omega,by omega,⟨bo,bu,?_⟩,o,u,?_⟩
  · intro x h
    have p := PortCross.forward h be
    have z := PortCross.forward p g.2.1
    exact ⟨(both z).1,z,(both z).2,w,J+1,y,side.1,y0,by omega,by omega,p⟩
  · intro x h
    have z := PortCross.forward h v
    have W := PortCross.forward z (show Hits (2^J*(2*w)) c from ⟨1,step q⟩)
    refine ⟨(both W).1,W,(both W).2,bypassSide ua side q z ?_⟩
    intro i s e
    obtain ⟨m,t,_⟩ := owner f q s z e
    have a0 := Nat.le_antisymm (mono m g (by omega)) (mono g m (by omega))
    subst i
    exact n t x h e

theorem ordinary : Side 1 2 := by
  have h : Hits 1 2 := ⟨1,rfl⟩
  exact ⟨⟨1,rfl⟩,h,CycleArms.off (by decide : 1%2=1) rfl h⟩
#print axioms fork
#print axioms ordinary
end SideSplit
