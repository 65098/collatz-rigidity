-- Lean 4.19.0. Requires EffectiveClear + MutualFamily.
import EffectiveClear
import MutualFamily
namespace EffectiveScale
open EffectiveFee JointDelay TimelyJoint SharedShell TimedPair SharedTrace
open PrimitiveRoots CrossScale Clock24 FloorVisits OddCharge Classical

def Family (P : Nat → Prop) (d J m : Nat) (f : Nat → Nat) :=
  (∀ i<m, f i<2^d ∧ P (2^d+f i)) ∧
  ∀ i<m, ∀ v<m, i≠v →
    f i≠f v ∧
    Strong P d (64*J) J (6*J) 1 (bottom d J) (stop d J) (fun _ => 2^d+f v) (f i) ∧
    LongClear d (2^d+f i) 1 (fun _ => 2^d+f v) ∧
    Transfers (2^d+f i) (2^d+f v) (64*J) (6*J) (stop d J)

theorem family (P : Nat → Prop) (C d r m : Nat)
    (b : 100≤r) (c : C*m≤2^r) (l : 112000*r≤d) (h : d≤2^r)
    (pos : 2^d<2*C*shell P d) :
    ∃ f, Family P d (112*r) m f := by
  let J := 112*r
  let j := 64*J
  let k := 6*J
  let w := count d J
  let T := stop d J
  let W := wide d j T
  let V := wide d (45*J) T
  let R := ScheduleShell.cost d j J k 1 (45*J) w T W V + billAt d J k T*d
  let h0 := bottom d J
  have g := fit (M:=1) b c (by omega) (by omega : 11200*r≤d) h (rfl : J=112*r)
  have many : m*(2*R)<20^J*shell P d := by
    have u := Nat.lt_of_le_of_lt g.small (Nat.mul_lt_mul_of_pos_left pos
      (show 0<20^J from Nat.pow_pos (by decide)))
    rw [Nat.mul_left_comm (20^J) (2*C)] at u
    apply Nat.lt_of_mul_lt_mul_left (a:=2*C)
    rw [show 2*C*(m*(2*R))=4*(C*m)*R by rw [show 4=2*2 by decide];ac_rfl]
    exact u
  have col := JointPair.column d j J k (45*J) w T W V g.large g.margin g.gap g.g
    g.start g.cut g.depth g.time g.cap g.size g.size2
  obtain ⟨f,a,e⟩ := MutualFamily.select (2^d) (20^J) R (fun i => P (2^d+i))
    (JointPair.Bad d j J k h0 T) (fun v _ => col v) m many
  have low : h0≤j := Nat.le_trans g.cut (by unfold j;omega)
  refine ⟨f,a,?_⟩
  intro i p v q u
  have y := e i p v q u
  have z := e v q i p (Ne.symm u)
  have A := JointPair.strongOfNotBad (P:=P) low (a i p).2 y
  have Z := TimedPair.transfer (d:=d) (k:=k) (T:=T) (i:=f i) (v:=f v)
    low (fun r => y (.inl r)) (fun r => z (.inl r))
  have tt : T≤20*d := stopBound g.start (by omega)
  exact ⟨Z.1,A,EffectiveScale.clear (by unfold J;omega) (by unfold J;omega) tt A,Z.2⟩

theorem exponential (P : Nat → Prop) (C d : Nat)
    (b : 22400000≤d) (c : C≤d) (pos : 2^d<2*C*shell P d) :
    ∃ f, Family P d (224*(d/224000)) (2^(d/224000)) f := by
  let s := d/224000
  have g : 100≤s := by unfold s;omega
  have a (v : Nat) (h : 100≤v) : 224000*(v+1)≤2^v := by
    induction v with
    | zero => omega
    | succ v ih =>
      by_cases w : v+1=100
      · rw [w];decide
      have := ih (by omega)
      rw [Nat.pow_succ];omega
  have u : d≤2^s := Nat.le_trans (by unfold s;omega) (a s g)
  have l : C*2^s≤2^(2*s) := by
    rw [Nat.two_mul,Nat.pow_add];exact Nat.mul_le_mul_right _ (by omega)
  have H := Nat.le_trans u (Nat.pow_le_pow_right (by decide : 0<2) (show s≤2*s by omega))
  have r := family P C d (2*s) _ (by omega) l (by unfold s;omega) H pos
  rw [show 112*(2*s)=224*(d/224000) by unfold s;omega] at r
  exact r

theorem disjoint {P : Nat → Prop} {d J m i v s t : Nat} {f : Nat → Nat}
    (a : Family P d J m f) (p : i<m) (q : v<m) (u : i≠v)
    (e : run (2^d+f i) s=run (2^d+f v) t) : 3*d<s ∧ 3*d<t := by
  have x := (a.2 i p v q u).2.2.1.1
  have y := (a.2 v q i p (Ne.symm u)).2.2.1.1
  exact ⟨Nat.lt_of_not_ge fun h => x s h ⟨0,by decide,t,e.symm⟩,
    Nat.lt_of_not_ge fun h => y t h ⟨0,by decide,s,e⟩⟩
#print axioms exponential
#print axioms disjoint
end EffectiveScale
