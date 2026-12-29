-- Lean 4.19 / 4.30.0-rc2. TwinCapacity and PortPlateau.
import TwinCapacity
import PortPlateau
import TwinSaving
namespace PortGap
open CrossScale Clock24 FloorRoot GateTest PrimitiveRoots CycleArms PortMinimum
open LastOdd TwinMinimum TwinCapacity

theorem owner {b j c r x : Nat} (f : Free b) (p : Port b j c)
    (s : Small b x) (g : Hits c r) (h : Hits x r) :
    Min b j x ∧ Hits c x ∧ ∀ y, Min b (j+1) y → x<y := by
  obtain ⟨i,m,l⟩ := s
  obtain ⟨k,d,le,w,q,u,v⟩ := PortPlateau.endpoint f m l
  obtain ⟨rfl,rfl⟩ := LastOdd.disjoint f p w g (PortCross.forward h q.1)
  exact ⟨u _ le (by omega),q.1,fun _ z => v _ _ (by omega) z⟩

theorem two {c : Nat} (u : c%3≠0) :
    ∃ i j b d, i<j ∧ j≤5 ∧ Port c i b ∧ Port c j d := by
  have aux (i j : Nat) (l : i<j) (s : j≤5)
      (a : (2^i*c)%9=2 ∨ (2^i*c)%9=8)
      (b : (2^j*c)%9=2 ∨ (2^j*c)%9=8) :
      ∃ i j b d, i<j ∧ j≤5 ∧ Port c i b ∧ Port c j d := by
    obtain ⟨x,p⟩ := (valid _ _).mpr a
    obtain ⟨y,q⟩ := (valid _ _).mpr b
    exact ⟨i,j,x,y,l,s,p,q⟩
  have z : c%9=1 ∨ c%9=2 ∨ c%9=4 ∨ c%9=5 ∨ c%9=7 ∨ c%9=8 := by omega
  rcases z with e|e|e|e|e|e
  · exact aux 1 3 (by decide) (by decide) (by omega) (by omega)
  · exact aux 0 2 (by decide) (by decide) (by omega) (by omega)
  · exact aux 1 5 (by decide) (by decide) (by omega) (by omega)
  · exact aux 2 4 (by decide) (by decide) (by omega) (by omega)
  · exact aux 3 5 (by decide) (by decide) (by omega) (by omega)
  · exact aux 0 4 (by decide) (by decide) (by omega) (by omega)

theorem freeParent {b j c : Nat} (f : Free b) (p : Port b j c) : Free c := by
  intro t h e
  have s := CycleArms.reverse h e (1+j)
  rw [hit p] at s
  exact LastOdd.off f p s

theorem avoid {c x : Nat} (f : Free c) (u : c%3≠0)
    (v : x%3≠0) (l : x<c) (g : Hits c x) :
    ∃ i d, i≤5 ∧ Port c i d ∧ ∀ r, Hits d r → ¬Hits x r := by
  obtain ⟨n,e⟩ := g
  rcases LastOdd.split v e with w|⟨k,y,a⟩
  · have := Nat.le_mul_of_pos_left c (show 0<2^n from Nat.pow_pos (by decide))
    omega
  have aux (i d : Nat) (p : Port c i d) (ne : i≠k) (r : Nat) (h : Hits d r)
      (s : Hits x r) : False := by
    have pp := a.1; obtain ⟨_,t,z,_⟩ := a
    exact ne (LastOdd.disjoint f p pp h (PortCross.forward s ⟨t,z⟩)).1
  obtain ⟨i,j,b,d,m,q,w,r⟩ := two u
  by_cases h : i=k
  · exact ⟨j,d,q,r,aux _ _ r (by omega)⟩
  exact ⟨i,b,by omega,w,aux _ _ w h⟩

def Hole (a d : Nat) := d%2=1 ∧ d%3≠0 ∧ Hits a d ∧
  ∀ r, Hits d r → ∀ x, Pool a x → ¬Hits x r

theorem gap {a t j c x : Nat} (m : Minimum a) (p : 0<t) (ret : run a t=a)
    (port : Port (2*T (T a)) j c) (h : Min (2*T (T a)) j x) (l : x<c) :
    ∃ d, 3*d<64*c ∧ Hole a d ∧ Hits c d := by
  obtain ⟨s,z⟩ := sides m p ret
  have f := free z
  have ac : Hits a c := PortCross.forward ⟨1+j,hit port⟩
    (PortCross.forward (show Hits (T (T a)) (2*T (T a)) from ⟨1,by simp [run,T]⟩) z.2.1)
  have alt : ∃ d, 3*d<64*c ∧ d%2=1 ∧ d%3≠0 ∧ Hits c d ∧
      (Hits c x → ∀ r, Hits d r → ¬Hits x r) := by
    by_cases w : Hits c x
    · obtain ⟨i,d,k,q,v⟩ := avoid (freeParent f port) port.2.1 h.1 l w
      have b := Nat.mul_le_mul_right c (Nat.pow_le_pow_right (by decide : 0<2) k)
      have e := q.2.2
      exact ⟨d,by omega,q.1,q.2.1,⟨_,hit q⟩,fun _ => v⟩
    · have := port.1
      exact ⟨c,by omega,port.1,port.2.1,⟨0,rfl⟩,fun a => False.elim (w a)⟩
  obtain ⟨d,b,o,u,g,n⟩ := alt
  refine ⟨d,b,⟨o,u,PortCross.forward g ac,?_⟩,g⟩
  intro r b y w q
  have rc := PortCross.forward b g
  rcases w with ⟨i,yy,_⟩|w
  · obtain ⟨i1,f1⟩ := PortCross.forward q (base yy).1
    obtain ⟨o1,y1⟩ := PortCross.forward rc (show Hits (2*T (T a)) c from ⟨_,hit port⟩)
    have ne := Nat.ne_of_lt (StablePorts.adjacent m p ret).1.2.2.2
    have F := CycleArms.entry f1 y1 s.2.2 z.2.2 (CycleArms.trans z.2.1 s.1)
      (CycleArms.trans s.2.1 z.1) ne
    exact F.2 0 (by omega) ⟨0,rfl⟩
  · obtain ⟨y0,y1,_⟩ := owner f port w rc q
    have eq := Nat.le_antisymm (mono h y0 (by omega)) (mono y0 h (by omega))
    subst y
    exact n y1 r b q
#print axioms gap
end PortGap

namespace PortGap
open CrossScale Clock24 FloorRoot GateTest PrimitiveRoots CycleArms PortMinimum
open LastOdd TwinMinimum TwinCapacity

def Cut (a k d : Nat) := Hole a d ∧ ∃ c, Port (2*T (T a)) (6*k-1) c ∧
  Hits c d ∧ 3*d<64*c

theorem progression {a t : Nat} (m : Minimum a) (p : 0<t) (ret : run a t=a)
    (k : Nat) (pos : 0<k) (ok : (T a+3*k)%9=2 ∨ (T a+3*k)%9=8) :
    ∃ d, Cut a k d := by
  have edge := (StablePorts.adjacent m p ret).1
  have r := edge.2.2.1
  have eq : 2^(6*k-1)*(2*T (T a))=2^(6*k)*T (T a) := by
    rw [← Nat.mul_assoc,← Nat.pow_succ,show (6*k-1).succ=6*k by omega]
  have rem : (2^(6*k)*T (T a))%9=8 := by
    rw [Nat.mul_mod,PortTable.residues,show 6*k%6=0 by omega,r]
  obtain ⟨c,u⟩ := (valid (2*T (T a)) (6*k-1)).mpr (.inr (by rwa [eq]))
  obtain ⟨x,h⟩ := existsMin (a:=2*T (T a)) (by omega) (6*k-1)
  have g : Min (T (T a)) (6*k) x := by
    unfold PortMinimum.Min at h ⊢
    rw [eq] at h
    exact h
  have b := TwinSaving.bound edge.2.1 g ok
  have w := u.2.2
  rw [eq] at w
  obtain ⟨d,l,f,q⟩ := gap m p ret u h (by omega)
  exact ⟨d,f,c,u,q,l⟩

theorem separate {a t k l d e r : Nat} (m : Minimum a) (p : 0<t) (ret : run a t=a)
    (x : Cut a k d) (y : Cut a l e) (u : Hits d r) (v : Hits e r) : k=l := by
  obtain ⟨_,_,b,c,_⟩ := x
  obtain ⟨_,_,g,h,_⟩ := y
  have w := (LastOdd.disjoint (free (sides m p ret).2) b g
    (PortCross.forward u c) (PortCross.forward v h)).1
  omega
#print axioms progression
#print axioms separate
end PortGap

namespace PortGap
open CrossScale Clock24 FloorRoot PrimitiveRoots OddCharge WordCover Classical TwinCapacity
open LastOdd PortMinimum TwinMinimum

theorem skipped {b j c x : Nat} (f : Free b) (p : Port b j c)
    (h : Min b j x) (g : Min b (j+1) x) {r y : Nat} (v : Hits c r)
    (s : Small b y) (u : Hits y r) : False := by
  obtain ⟨a,_,t⟩ := owner f p s v u
  exact Nat.not_lt_of_ge (mono h a (by omega)) (t _ g)

theorem finiteGap {a t d : Nat} (m : Minimum a) (p : 0<t) (ret : run a t=a)
    (h : Hole a d) (L N : Nat) (F : Nat → Nat) (P : Nat → Prop) :
    bill (fun x => tally (fun i => Pool a x ∧ P i ∧ Hits x (F i)) N) L +
      tally (fun i => P i ∧ Hits d (F i)) N ≤ tally (fun i => P i ∧ Hits a (F i)) N := by
  have q := TwinCapacity.budget m p ret L N F (fun i => P i ∧ ¬Hits d (F i))
  apply Nat.le_trans (Nat.add_le_add_right (Nat.le_trans _ q) _)
  · unfold tally
    rw [← TripleAverage.add]
    apply HubVariance.mono
    intro i _
    by_cases v : Hits d (F i)
    · have f := PortCross.forward v h.2.2.1
      simp [bit,v,f]
    · simp [bit,v] <;> split <;> simp_all
  · apply HubVariance.mono
    intro x _
    unfold tally
    apply HubVariance.mono
    intro i _
    by_cases r : Pool a x ∧ P i ∧ Hits x (F i)
    · have n : ¬Hits d (F i) := fun b => h.2.2.2 _ b _ r.1 r.2.2
      simp [bit,n] <;> split <;> simp_all
    · simp [bit,r]
#print axioms skipped
#print axioms finiteGap
end PortGap

namespace PortGap
open CrossScale Clock24 FloorRoot
theorem existsHole {a t : Nat} (m : Minimum a) (p : 0<t) (ret : run a t=a) :
    ∃ d, Hole a d := by
  have r := (StablePorts.adjacent m p ret).2.1
  rcases r with h|h
  · obtain ⟨d,g⟩ := progression m p ret 2 (by decide) (by omega)
    exact ⟨d,g.1⟩
  · obtain ⟨d,g⟩ := progression m p ret 1 (by decide) (by omega)
    exact ⟨d,g.1⟩
#print axioms existsHole
end PortGap

namespace PortGap
open CrossScale Clock24 FloorRoot PortMinimum LastOdd TwinCapacity

theorem bounded {a t : Nat} (m : Minimum a) (p : 0<t) (ret : run a t=a) :
    ∃ d, Hole a d ∧ 9*d<524288*T (T a) := by
  have r := (StablePorts.adjacent m p ret).2.1
  rcases r with h|h
  · obtain ⟨d,g,c,w,_,l⟩ := progression m p ret 2 (by decide) (by omega)
    have := w.2.2
    exact ⟨d,g,by omega⟩
  · obtain ⟨d,g,c,w,_,l⟩ := progression m p ret 1 (by decide) (by omega)
    have := w.2.2
    exact ⟨d,g,by omega⟩

theorem iffGap {a t j c x : Nat} (m : Minimum a) (p : 0<t) (ret : run a t=a)
    (port : Port (2*T (T a)) j c) (h : Min (2*T (T a)) j x) :
    (∃ d, Hole a d ∧ Hits c d) ↔ x<c := by
  constructor
  · rintro ⟨d,g,w⟩
    have l := h.2.2 c port.2.1 ⟨1,step port⟩
    have s := port.2.2
    apply Nat.lt_of_le_of_ne l
    intro eq
    subst x
    exact g.2.2.2 d ⟨0,rfl⟩ c (.inr ⟨j,h,by omega⟩) w
  · intro l
    obtain ⟨d,_,g,w⟩ := gap m p ret port h l
    exact ⟨d,g,w⟩
#print axioms bounded
#print axioms iffGap
end PortGap
