import Proofs.FirstThreshold
import PortMinimum
import Proofs.HighPorts
import PortTable
import ExplicitPorts
import SharedDensity
import Proofs.UnitLift
import Proofs.StablePrefix
import Proofs.StablePort

namespace BranchDensity
open StableEntry StableBasin FloorRoot EffectiveScale CrossScale Clock24
open SharedDensity OddCharge WordCover Classical PrimitiveRoots ForwardFloors SharedShell

private theorem mono {P Q : Prop} (imp : P → Q) : bit P ≤ bit Q := by
  by_cases h : P
  · simp [bit,h,imp h]
  · simp [bit,h]

theorem «prefix» {b c : Nat} (o : c%2=1) (u : c%3≠0) (hit : Hits b c) :
    ∃ A L : Nat, ∀ d≥L, 2^d ≤ A*tally (Base b) (2^d) := by
  obtain ⟨A,L,q⟩ := StableDensity.baseDensity c o u
  refine ⟨A,L,?_⟩
  intro d h
  apply Nat.le_trans (q d h)
  apply Nat.mul_le_mul_left
  unfold tally
  apply HubVariance.mono
  intro i _
  exact mono (fun p => ⟨CycleArms.trans p.1 hit,p.2⟩)

/-- The constants and shell may depend on the prescribed predecessor.
The list is chosen only after the shell has been fixed. -/
theorem filtered (b : Nat) (u : b%3≠0) :
    ∃ C B L : Nat, ∀ s≥L, ∀ m, 378*(B+m)≤s →
      ∃ d, s≤d ∧ d<s+2*C ∧ ∀ M≤d, ∀ U : Nat → Nat,
        2^d < 4*C*shell (fun x => (Base b x ∧ Falling B m x) ∧ LongClear d x M U) d := by
  obtain ⟨z,o,y,hit⟩ := UnitLift.lift b u
  obtain ⟨c,L,g⟩ := «prefix» o y hit
  refine ⟨2*c,88*c,L+2*c+11200000+b,?_⟩
  intro s h m w
  have t := ForwardFloors.retain (Base b) (fun _ z => z.2.1) c (88*c) (s+2*(2*c)) m
    (by unfold depth;omega) (Nat.le_of_lt Nat.lt_two_pow_self) (g _ (by omega))
  obtain ⟨d,l,v,r⟩ := selectShell _ _ _ t
  exact ⟨d,l,v,fun M small U => manyClear _ _ _ M U (by omega) (by omega) small r⟩

def Branch (a b B m d M : Nat) (U : Nat → Nat) (x : Nat) :=
  StableSource a B m d x ∧ LongClear d x M U ∧
    ∃ r, 3*d<r ∧ run x r=b ∧
      (¬Hits b a → ∀ t, StableEntry.First a b t →
        StableEntry.First a x (r+t) ∧ run x (r+t)=run b t)

theorem source {a B m d x : Nat} (p : Minimum a) (big : a<x)
    (u : Base a x) (v : Falling B m x) (q : LongClear d x 1 (fun _ => a)) :
    StableSource a B m d x := by
  obtain ⟨sel,guard⟩ := StableDensity.selected p u
  obtain ⟨n,first⟩ := beginAt guard u.1
  have late : 3*d<n := by
    obtain ⟨j,eq⟩ := first.1.1
    exact Nat.lt_of_not_ge fun z => q.1 n z ⟨0,by decide,j,eq⟩
  exact ⟨u,sel,v,guard,q,n,first,late,stable guard first.1,
    (StableSplit.classify p u big first).2⟩

theorem mass {a b : Nat} (p : Minimum a) (u : b%3≠0) (ab : Hits a b) :
    ∃ C B L : Nat, ∀ s≥L, ∀ m, 378*(B+m)≤s →
      ∃ d, s≤d ∧ d<s+2*C ∧ ∀ M<d, ∀ U : Nat → Nat,
        2^d < 4*C*shell (Branch a b B m d M U) d := by
  obtain ⟨C,B,L,q⟩ := filtered b u
  refine ⟨C,B,L+a,?_⟩
  intro s h m w
  obtain ⟨d,l,v,r⟩ := q s (by omega) m w
  refine ⟨d,l,v,?_⟩
  intro M small U
  let V := fun i => if i=M then b else U i
  apply Nat.lt_of_lt_of_le (r (M+1) small V)
  apply Nat.mul_le_mul_left
  unfold shell tally
  apply HubVariance.mono
  intro i _
  apply mono
  rintro ⟨⟨base,fall⟩,clear⟩
  have old : LongClear d (2^d+i) M U := by
    refine ⟨?_,clear.2⟩
    rintro t ht ⟨j,hj,k,eq⟩
    exact clear.1 t ht ⟨j,by omega,k,by simpa [V,show j≠M by omega] using eq⟩
  have only : LongClear d (2^d+i) 1 (fun _ => b) := by
    refine ⟨?_,clear.2⟩
    rintro t ht ⟨j,hj,k,eq⟩
    exact clear.1 t ht ⟨M,by omega,k,by simpa [V] using eq⟩
  have big : d<2^d := Nat.lt_two_pow_self
  obtain ⟨ba,ca,late⟩ := StablePrefix.branch ab base only
  obtain ⟨t,eq⟩ := base.1
  exact ⟨source p (by omega) ba fall ca,old,t,late t eq,eq,
    fun off _ first => StablePort.splice off eq first rfl⟩

/-- The shell and constants are allowed to depend on the branch. -/
def Frequent (a b : Nat) (P : Nat → Prop) :=
  ∃ C B L : Nat, ∀ s≥L, ∀ m, 378*(B+m)≤s →
    ∃ d, s≤d ∧ d<s+2*C ∧ ∀ M<d, ∀ U : Nat → Nat,
      2^d < 4*C*shell (fun x => Branch a b B m d M U x ∧ P x) d

theorem restrict {a b : Nat} (p : Minimum a) (u : b%3≠0) (h : Hits a b)
    (P : Nat → Prop) (imp : ∀ x, Base b x → P x) : Frequent a b P := by
  obtain ⟨C,B,L,q⟩ := mass p u h
  refine ⟨C,B,L,?_⟩
  intro s l m w
  obtain ⟨d,v,k,r⟩ := q s l m w
  refine ⟨d,v,k,?_⟩
  intro M n U
  apply Nat.lt_of_lt_of_le (r M n U)
  apply Nat.mul_le_mul_left
  unfold shell tally
  apply HubVariance.mono
  intro i _
  apply mono
  intro t
  obtain ⟨j,_,eq,_⟩ := t.2.2
  exact ⟨t,imp _ ⟨⟨j,eq⟩,t.1.1.2⟩⟩

open LastOdd in
theorem freePort {a : Nat} (p : Minimum a) (f : Free a)
    (modulus : a%3=1 ∨ a%9=5) :
    ∃ j b, PortTable.Exceptional j ∧ Port a j b ∧
      Frequent a b (fun x => ∃ n, At a x n j b ∧ StableEntry.First a x n ∧
        (∀ t<n, run x t≠a) ∧ (∀ l≤j, run x (n-l)=2^l*a)) := by
  obtain ⟨j,b,h,z⟩ := PortTable.witness modulus
  exact ⟨j,b,h,z,restrict p z.2.1 ⟨1+j,hit z⟩ _
    (fun _ q => (PortTable.primitive p f z q).2.2)⟩

open ExplicitPorts in
def Via (a u x : Nat) :=
  ∃ k, run x k=anchor u ∧ StableEntry.First a x (k+(steps u+1)) ∧
    run x (k+(steps u+1))=T u

open ExplicitPorts in
theorem port {a u : Nat} (p : Minimum a) (h : Source a u) :
    Frequent a (anchor u) (Via a u) := by
  apply restrict p h.2.1 h.2.2.1
  intro x q
  obtain ⟨k,e⟩ := q.1
  exact ⟨k,e,(ExplicitPorts.lift p h e).2.2⟩

open ExplicitPorts in
theorem periodicPorts {a t : Nat} (p : Minimum a) (pos : 0<t) (ret : run a t=a) :
    AdjacentCycle.Edge (T a) (T (T a)) ∧
    Frequent a (anchor a) (Via a a) ∧
    Frequent a (anchor (T a)) (Via a (T a)) := by
  obtain ⟨h,g,_,_,e⟩ := ExplicitPorts.both p pos ret
  exact ⟨e,port p h,port p g⟩

/- The height is prescribed before choosing either shell. The density
constant and starting scale can both depend on that height. -/
open LastOdd PairDelay in
theorem highMass {a : Nat} (p : Minimum a) (f : Free a)
    (u : a%3=1 ∨ a%9=5) (H : Nat) :
    ∃ j C L : Nat, H<2^j*a ∧
      ∀ d≥L, ∀ e≥L, ∀ M<d, ∀ N<e, ∀ U V : Nat → Nat,
        2^d*2^e < C*pairs (2^d) (2^e) (fun i v =>
          LatePair (2^j*a) (2^j*a) d e M N U V i v ∧
          Guard a (2^d+i) ∧ Guard a (2^e+v) ∧
          Hits a (2^d+i) ∧ Hits a (2^e+v)) := by
  obtain ⟨j,k,b,c,l,h,g,w⟩ := HighPorts.high u H
  obtain ⟨A,B,r⟩ := basinClear b h.1 h.2.1
  obtain ⟨D,E,s⟩ := basinClear c g.1 g.2.1
  refine ⟨j,A*D,B+E,w,?_⟩
  intro d hd e he M m N n U V
  apply RectMass.strict _ _ _ _ _ _ _ _
    (r d (by omega) (2^j*a) M m U) (s e (by omega) (2^j*a) N n V)
  intro i _ v _ x y
  have ra := CycleArms.trans x.1 (show Hits a b from ⟨_,hit h⟩)
  have rb := CycleArms.trans y.1 (show Hits a c from ⟨_,hit g⟩)
  exact ⟨⟨x.2.1,y.2.1,HighPorts.cross f l h g x y⟩,protect p ra,protect p rb,ra,rb⟩

open LastOdd PairDelay in
theorem highAncestorMass {a : Nat} (p : Minimum a) (f : Free a)
    (u : a%3=1 ∨ a%9=5) (H : Nat) :
    ∃ j y C L : Nat, PortMinimum.Min a j y ∧ H<y ∧
      ∀ d≥L, ∀ e≥L, ∀ M<d, ∀ N<e, ∀ U V : Nat → Nat,
        2^d*2^e < C*pairs (2^d) (2^e) (fun i v =>
          LatePair (2^j*a) (2^j*a) d e M N U V i v ∧
          Guard a (2^d+i) ∧ Guard a (2^e+v) ∧
          Hits a (2^d+i) ∧ Hits a (2^e+v)) := by
  obtain ⟨K,h⟩ := PortMinimum.escapes f H
  obtain ⟨j,C,L,w,q⟩ := highMass p f u (2^K*a)
  have l : K<j := Nat.lt_of_not_ge fun r =>
    Nat.not_le_of_gt w (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) r))
  obtain ⟨y,g⟩ := PortMinimum.existsMin p.2.1 j
  exact ⟨j,y,C,L,g,h j l y g,q⟩

open FirstBudget LastOdd in
theorem densityWindow {a : Nat} (p : Minimum a) (f : Free a)
    (u : a%3=1 ∨ a%9=5) (H K : Nat) :
    ∃ j y C : Nat, PortMinimum.Min a j y ∧ H<y ∧ K<C ∧
      Persistent (2^j*a) C ∧
      ∀ L, ∃ d≥L, K*Mass (2^j*a) d d ≤ 2^d*2^d := by
  obtain ⟨B,g⟩ := smallOften K
  obtain ⟨j,y,C,L,m,h,q⟩ := highAncestorMass p f u (B+H)
  have le : y≤2^j*a := m.2.2 _ (PortMinimum.unit p.2.1 _) ⟨0,rfl⟩
  have low := g (2^j*a) (by omega)
  have high (d : Nat) (hd : L+1≤d) : 2^d*2^d < C*Mass (2^j*a) d d := by
    apply Nat.lt_of_lt_of_le (q d (by omega) d (by omega) 0 (by omega) 0 (by omega)
      (fun _ => 0) (fun _ => 0))
    apply Nat.mul_le_mul_left
    unfold Mass PairDelay.pairs
    apply HubVariance.mono
    intro i _
    apply HubVariance.mono
    intro v _
    apply mono
    rintro ⟨⟨_,_,s,_,first,_,eq,_⟩,_⟩
    exact ⟨s,first,eq⟩
  obtain ⟨d,l,w⟩ := low (L+1)
  have lt : K<C := Nat.lt_of_not_ge fun e =>
    Nat.not_le_of_gt (high d l) (Nat.le_trans (Nat.mul_le_mul_right _ e) w)
  exact ⟨j,y,C,m,by omega,lt,⟨L+1,high⟩,low⟩

open Lean in
run_cmd do
  let env ← getEnv
  for n in #[`BranchDensity.densityWindow, `FirstBudget.smallOften,
      `BranchDensity.highAncestorMass, `PortMinimum.escapes,
      `BranchDensity.highMass, `HighPorts.high, `HighPorts.cross,
      `BranchDensity.freePort, `BranchDensity.periodicPorts,
      `BranchDensity.mass, `BranchDensity.filtered, `BranchDensity.prefix,
      `StablePort.splice, `StablePrefix.branch, `UnitLift.bounded] do
    let some ci := env.find? n | throwError "Missing {n}"
    unless ci.isTheorem do throwError "Not a theorem {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {axs}"
    logInfo m!"Checked {n} {axs}"
end BranchDensity
