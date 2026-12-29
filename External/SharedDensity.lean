import Proofs.StableSplit
import StableDensity
import Proofs.LateBasin
import Proofs.RectMass
import Proofs.ArmFamilies
import FamilyControl
import EffectiveClear
import EffectiveScale
import CycleDensity
import Proofs.PairPrune
import Proofs.JointMismatch
import Proofs.JointPair
import Proofs.TimedPair
import Proofs.TimedSchedule
import Proofs.ScheduleShell
import Proofs.DeadlineTrace
import ForwardDensity
import Proofs.SharedShell
import GatePacking
import SharedFloors

namespace SharedDensity
open PrimitiveRoots PrimitiveDensity ForwardFloors SharedShell GateTest

/-- First choose a shell for the same set of sources. The gate threshold
and list can then be chosen adaptively, without changing that shell. -/
theorem necessary (h : ∃ x, 0<x ∧ ¬Converges x) :
    ∃ C D L : Nat, ∀ l≥L, ∀ m, 378*(D+m)≤l →
      ∃ d, l≤d ∧ d<l+2*C ∧
        ∀ B n W r (U : Nat → Nat), 2*n≤B → n*(2*2^d)<B*W →
          4*C*(2*W*(n+1)*r)≤2^d →
          2^d < 4*C*tally (Outside (fun x => Selected x ∧ Falling D m x) d B n r U) (2^d) := by
  obtain ⟨C,D,L,g⟩ := ForwardDensity.necessary h
  refine ⟨C,D,L,?_⟩
  intro l hl m hm
  obtain ⟨d,p,q,t⟩ := selectShell (fun x => Selected x ∧ Falling D m x) C l
    (g _ (by omega) m (by omega))
  exact ⟨d,p,q,fun B n W r U => remaining _ C d B n W r U t⟩

open Lean in
run_cmd do
  let env ← getEnv
  for n in #[`SharedDensity.necessary, `SharedShell.selectShell, `SharedShell.remaining,
      `SharedGate.batch, `GatePacking.packing, `SharedFloors.joint, `SharedFloors.clock] do
    let some ci := env.find? n | throwError "Missing {n}"
    unless ci.isTheorem do throwError "Not a theorem {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {axs}"
    logInfo m!"Checked {n} {axs}"
end SharedDensity

namespace SharedDensity
open PrimitiveRoots PrimitiveDensity ForwardFloors SharedShell GateTest

/-- Choose d before the arrival cutoff and the anchor orbits. A surviving
source lands in time and avoids every anchor until H steps after landing. -/
theorem afterLanding (h : ∃ x, 0<x ∧ ¬Converges x) :
    ∃ C D L : Nat, ∀ s≥L, ∀ r, 378*(D+r)≤s →
      ∃ d, s≤d ∧ d<s+2*C ∧
        ∀ k m T B W l M H (U : Nat → Nat), 2≤k → m*(k-1)+9*k≤d+1 →
          2*T<2^(d+1-m*(k-1)) → m*(9*k)≤T →
          2^(d+1-m*(k-1))≤B+1 → m*(9*k)*(2*2^d)<B*W →
          B<2^l → 9*k≤l+H →
          4*C*DeadlineTrace.cost d k m T W l M H ≤ 20^k*2^d →
          2^d < 4*C*tally (DeadlineTrace.Clean (fun x => Selected x ∧ Falling D r x)
            d B (m*(9*k)) M H U) (2^d) := by
  obtain ⟨C,D,L,g⟩ := ForwardDensity.necessary h
  refine ⟨C,D,L,?_⟩
  intro s hs r hr
  obtain ⟨d,p,q,t⟩ := selectShell (fun x => Selected x ∧ Falling D r x) C s
    (g _ (by omega) r (by omega))
  exact ⟨d,p,q,fun k m T B W l M H U => DeadlineTrace.retain _ C d k m T B W l M H U t⟩

/-- This complement includes sources that never land. -/
theorem scheduleOutside (h : ∃ x, 0<x ∧ ¬Converges x) :
    ∃ C D L : Nat, ∀ s≥L, ∀ r, 378*(D+r)≤s →
      ∃ d, s≤d ∧ d<s+2*C ∧
        ∀ j J k M b w T W V (U : Nat → Nat),
          j<d → 3*J≤k → b+3*k+10≤j → 9*k≤j+1 → 2≤J →
          d+1-w*(J-1)≤b → w*(J-1)+9*J≤d+1 →
          T=w*(9*J) → 2*T<2^(d+1-w*(J-1)) →
          T*(2*2^d)<2^j*W → T*(2*2^d)<(2^b-1)*V →
          4*C*ScheduleShell.cost d j J k M b w T W V ≤ 20^J*2^d →
          2^d < 4*C*tally (ScheduleShell.Outside (fun x => Selected x ∧ Falling D r x)
            d j k M U) (2^d) := by
  obtain ⟨C,D,L,g⟩ := ForwardDensity.necessary h
  refine ⟨C,D,L,?_⟩
  intro s hs r hr
  obtain ⟨d,p,q,t⟩ := selectShell (fun x => Selected x ∧ Falling D r x) C s
    (g _ (by omega) r (by omega))
  exact ⟨d,p,q,fun j J k M b w T W V U =>
    ScheduleShell.retain _ C d j J k M b w T W V U t⟩

/-- Same budget as scheduleOutside, retaining actual arrivals by T. -/
theorem scheduleLanded (h : ∃ x, 0<x ∧ ¬Converges x) :
    ∃ C D L : Nat, ∀ s≥L, ∀ r, 378*(D+r)≤s →
      ∃ d, s≤d ∧ d<s+2*C ∧
        ∀ j J k M b w T W V (U : Nat → Nat),
          j<d → 3*J≤k → b+3*k+10≤j → 9*k≤j+1 → 2≤J →
          d+1-w*(J-1)≤b → w*(J-1)+9*J≤d+1 →
          T=w*(9*J) → 2*T<2^(d+1-w*(J-1)) →
          T*(2*2^d)<2^j*W → T*(2*2^d)<(2^b-1)*V →
          4*C*ScheduleShell.cost d j J k M b w T W V ≤ 20^J*2^d →
          2^d < 4*C*tally (TimedSchedule.Clean (fun x => Selected x ∧ Falling D r x)
            d j k M (d+1-w*(J-1)) T U) (2^d) := by
  obtain ⟨C,D,L,g⟩ := ForwardDensity.necessary h
  refine ⟨C,D,L,?_⟩
  intro s hs r hr
  obtain ⟨d,p,q,t⟩ := selectShell (fun x => Selected x ∧ Falling D r x) C s
    (g _ (by omega) r (by omega))
  exact ⟨d,p,q,fun j J k M b w T W V U =>
    TimedSchedule.retain _ C d j J k M b w T W V U t⟩

theorem pairLanded (h : ∃ x, 0<x ∧ ¬Converges x) :
    ∃ C D L : Nat, ∀ s≥L, ∀ r, 378*(D+r)≤s →
      ∃ d, s≤d ∧ d<s+2*C ∧
        ∀ j J k b w T W V : Nat,
          j<d → 3*J≤k → b+3*k+10≤j → 9*k≤j+1 → 2≤J →
          d+1-w*(J-1)≤b → w*(J-1)+9*J≤d+1 →
          T=w*(9*J) → 2*T<2^(d+1-w*(J-1)) →
          T*(2*2^d)<2^j*W → T*(2*2^d)<(2^b-1)*V →
          4*C*ScheduleShell.cost d j J k 1 b w T W V ≤ 20^J*2^d →
          ∃ i<2^d, ∃ v<2^d, i≠v ∧
            (Selected (2^d+i) ∧ Falling D r (2^d+i)) ∧
            (Selected (2^d+v) ∧ Falling D r (2^d+v)) ∧
            TimedPair.Transfers (2^d+i) (2^d+v) j k T := by
  obtain ⟨C,D,L,g⟩ := ForwardDensity.necessary h
  refine ⟨C,D,L,?_⟩
  intro s hs r hr
  obtain ⟨d,p,q,t⟩ := selectShell (fun x => Selected x ∧ Falling D r x) C s
    (g _ (by omega) r (by omega))
  exact ⟨d,p,q,fun j J k b w T W V =>
    TimedPair.retain _ C d j J k b w T W V t⟩

theorem jointLanded (h : ∃ x, 0<x ∧ ¬Converges x) :
    ∃ C D L : Nat, ∀ s≥L, ∀ r, 378*(D+r)≤s →
      ∃ d, s≤d ∧ d<s+2*C ∧
        ∀ j J k b w T W V : Nat,
          j<d → 3*J≤k → b+3*k+10≤j → 9*k≤j → 2≤J →
          d+1-w*(J-1)≤b → w*(J-1)+9*J≤d+1 →
          T=w*(9*J) → 2*T<2^(d+1-w*(J-1)) →
          T*(2*2^d)<2^j*W → T*(2*2^d)<(2^b-1)*V →
          4*C*(ScheduleShell.cost d j J k 1 b w T W V + JointDelay.billAt d J k T*d) ≤ 20^J*2^d →
          ∃ i<2^d, ∃ v<2^d, i≠v ∧
            TimelyJoint.Strong (fun x => Selected x ∧ Falling D r x)
              d j J k 1 (d+1-w*(J-1)) T (fun _ => 2^d+v) i ∧
            TimelyJoint.Strong (fun x => Selected x ∧ Falling D r x)
              d j J k 1 (d+1-w*(J-1)) T (fun _ => 2^d+i) v ∧
            TimedPair.Transfers (2^d+i) (2^d+v) j k T := by
  obtain ⟨C,D,L,g⟩ := ForwardDensity.necessary h
  refine ⟨C,D,L,?_⟩
  intro s hs r hr
  obtain ⟨d,p,q,t⟩ := selectShell (fun x => Selected x ∧ Falling D r x) C s
    (g _ (by omega) r (by omega))
  exact ⟨d,p,q,fun j J k b w T W V =>
    JointPair.retain _ C d j J k b w T W V t⟩

/-- Under an exotic cycle, conditional on the joint budget, mismatches
survive deletion in both directions on every sufficiently large dyadic shell. -/
theorem cycleKept (e : CycleArms.Exotic) :
    ∃ C L : Nat, ∀ d, L≤2^d →
        ∀ j J k b w T W V : Nat,
          j<d → 3*J≤k → b+3*k+10≤j → 9*k≤j → 2≤J →
          d+1-w*(J-1)≤b → w*(J-1)+9*J≤d+1 →
          T=w*(9*J) → 2*T<2^(d+1-w*(J-1)) →
          T*(2*2^d)<2^j*W → T*(2*2^d)<(2^b-1)*V →
          4*C*(ScheduleShell.cost d j J k 1 b w T W V + JointDelay.billAt d J k T*d) ≤ 20^J*2^d →
          2^d*2^d ≤ 2*C*PairDelay.pairs (2^d) (2^d)
            (JointMismatch.Kept d j J k (d+1-w*(J-1)) T) := by
  obtain ⟨C,L,q⟩ := CycleDensity.positive e
  refine ⟨C,L,?_⟩
  intro d ld j J k b w T W V large margin gap g start cut depth time cap size size2 small
  exact PairPrune.retain (2^d) (20^J) _ C
    (fun i v => CycleArms.Mismatch (2^d+i) (2^d+v))
    (JointPair.Bad d j J k (d+1-w*(J-1)) T)
    (fun v _ => JointPair.column d j J k b w T W V large margin gap g start cut depth
      time cap size size2 v)
    (q _ _ ld ld) small (Nat.pow_pos (by decide))

open EffectiveScale in
theorem cycleEffective (e : CycleArms.Exotic) :
    ∃ C L : Nat, ∀ d≥L, ∃ r, 100≤r ∧ (r=100 ∨ 2^(r-1)<d) ∧
      let J := 112*r
      2^d*2^d ≤ 2*C*PairDelay.pairs (2^d) (2^d)
        (JointMismatch.Kept d (64*J) J (6*J) (bottom d J) (stop d J)) := by
  obtain ⟨C,L,q⟩ := cycleKept e
  refine ⟨C,L+C+1120000,?_⟩
  intro d hd
  obtain ⟨r,a,b,c,u⟩ := scale d (by omega)
  have f := fit (C:=C) (M:=1) a (by omega) (by omega) b c rfl
  have ld : d<2^d := Nat.lt_two_pow_self
  exact ⟨r,a,u,q d (by omega) _ _ _ _ _ _ _ _ f.large f.margin f.gap f.g f.start
    f.cut f.depth f.time f.cap f.size f.size2 f.small⟩

open EffectiveScale in
theorem jointEffective (e : ∃ x, 0<x ∧ ¬Converges x) :
    ∃ C D L : Nat, ∀ s≥L, ∀ r, 378*(D+r)≤s →
      ∃ d, s≤d ∧ d<s+2*C ∧ ∃ a, 100≤a ∧ (a=100 ∨ 2^(a-1)<d) ∧
        let J := 112*a
        ∃ i<2^d, ∃ v<2^d, i≠v ∧
          TimelyJoint.Strong (fun x => Selected x ∧ Falling D r x)
            d (64*J) J (6*J) 1 (bottom d J) (stop d J) (fun _ => 2^d+v) i ∧
          TimelyJoint.Strong (fun x => Selected x ∧ Falling D r x)
            d (64*J) J (6*J) 1 (bottom d J) (stop d J) (fun _ => 2^d+i) v ∧
          TimedPair.Transfers (2^d+i) (2^d+v) (64*J) (6*J) (stop d J) := by
  obtain ⟨C,D,L,q⟩ := jointLanded e
  refine ⟨C,D,L+C+1120000,?_⟩
  intro s hs r hr
  obtain ⟨d,p,t,g⟩ := q s (by omega) r hr
  obtain ⟨a,l,b,c,u⟩ := scale d (by omega)
  have f := fit (C:=C) (M:=1) l (by omega) (by omega) b c rfl
  exact ⟨d,p,t,a,l,u,g _ _ _ _ _ _ _ _ f.large f.margin f.gap f.g f.start
    f.cut f.depth f.time f.cap f.size f.size2 f.small⟩

open EffectiveScale in
theorem clearShell (e : ∃ x, 0<x ∧ ¬Converges x) :
    ∃ C D L : Nat, ∀ s≥L, ∀ r, 378*(D+r)≤s →
      ∃ d, s≤d ∧ d<s+2*C ∧
        (∀ M≤d, ∀ U : Nat → Nat,
          2^d < 4*C*tally (fun i => (Selected (2^d+i) ∧ Falling D r (2^d+i)) ∧
            LongClear d (2^d+i) M U) (2^d)) ∧
        ∃ i<2^d, ∃ v<2^d, i≠v ∧
          (Selected (2^d+i) ∧ Falling D r (2^d+i)) ∧
          (Selected (2^d+v) ∧ Falling D r (2^d+v)) ∧
          LongClear d (2^d+i) 1 (fun _ => 2^d+v) ∧
          LongClear d (2^d+v) 1 (fun _ => 2^d+i) := by
  obtain ⟨C,D,L,g⟩ := ForwardDensity.necessary e
  refine ⟨C,D,L+C+11200000,?_⟩
  intro s hs r hr
  obtain ⟨d,p,q,t⟩ := selectShell (fun x => Selected x ∧ Falling D r x) C s
    (g _ (by omega) r (by omega))
  refine ⟨d,p,q,fun M m U => manyClear _ C d M U (by omega) (by omega) m t,?_⟩
  obtain ⟨_,_,_,i,a,v,b,n,u,w,h,k,_⟩ := pairClear _ C d (by omega) (by omega) t
  exact ⟨i,a,v,b,n,u.1.1,w.1.1,h,k⟩

open CycleArms FloorRoot EffectiveScale in
theorem lateRectangle :
    Exotic ↔ ∃ z v b c L : Nat, AdjacentCycle.Edge z v ∧
      ∀ d≥L, ∃ f g,
        Family (Hits b) d (224*(d/224000)) (2^(d/224000)) f ∧
        Family (Hits c) d (224*(d/224000)) (2^(d/224000)) g ∧
        ∀ i<2^(d/224000), ∀ j<2^(d/224000),
          ArmFamilies.LateEdge z v d (2^d+f i) (2^d+g j) := by
  constructor
  · intro e
    obtain ⟨z,v,h,b,c,o,u,r,w,q⟩ := AdjacentCycle.edge e
    obtain ⟨B,p⟩ := FamilyControl.basin b o u
    obtain ⟨C,t⟩ := FamilyControl.basin c r w
    refine ⟨z,v,b,c,B+C+224000,h,?_⟩
    intro d hd
    obtain ⟨f,a⟩ := p d (by omega)
    obtain ⟨g,l⟩ := t d (by omega)
    have size : 2≤2^(d/224000) :=
      Nat.pow_le_pow_right (by decide : 0<2) (by omega : 1≤d/224000)
    exact ⟨f,g,a,l,fun _ m _ n => ArmFamilies.cross q a l size m n⟩
  · rintro ⟨z,v,b,c,L,h,q⟩
    let d := L+2
    obtain ⟨f,g,_,_,a⟩ := q d (by unfold d; omega)
    have p : 0<2^(d/224000) := Nat.pow_pos (by decide)
    obtain ⟨s,t,u,w,l,r,_,_⟩ := a 0 p 0 p
    have k : d<2^d := Nat.lt_two_pow_self
    have j : 1<d := by unfold d; omega
    exact criterion (x:=2^d+f 0) (y:=2^d+g 0) (by omega) (by omega)
      ⟨s,t,u,w,by rw [l,r]; exact Nat.ne_of_lt h.2.2.2⟩

open FloorRoot in
theorem basinClear (b : Nat) (o : b%2=1) (u : b%3≠0) :
    ∃ A L : Nat, ∀ d≥L, ∀ z M, M<d → ∀ U : Nat → Nat,
      2^d < A*tally (LateBasin.Good b z d M U) (2^d) := by
  obtain ⟨C,L,q⟩ := FloorRootDensity.shell b o u
  refine ⟨4*C,L+C+11200000,?_⟩
  intro d hd z M m U
  have p : d<2^d := Nat.lt_two_pow_self
  have h : 2^d≤C*shell (Hits b) d := q (2^d) (by omega)
  apply LateBasin.retain b z C d M U (by omega) (by omega) m
  rw [Nat.mul_assoc]
  omega

open EffectiveScale PairTrace CrossScale Clock24 in
def LatePair (z v d e M N : Nat) (U V : Nat → Nat) (i j : Nat) :=
  let x := 2^d+i
  let y := 2^e+j
  LongClear d x M U ∧ LongClear e y N V ∧
    ∃ s t, First x y s ∧ First y x t ∧ run x s=z ∧ run y t=v ∧ 3*d<s ∧ 3*e<t

open CycleArms PairDelay in
theorem lateMass :
    Exotic ↔ ∃ z v C L : Nat, AdjacentCycle.Edge z v ∧
      ∀ d≥L, ∀ e≥L, ∀ M<d, ∀ N<e, ∀ U V : Nat → Nat,
        2^d*2^e < C*pairs (2^d) (2^e) (LatePair z v d e M N U V) := by
  constructor
  · intro h
    obtain ⟨z,v,g,b,c,o,u,r,w,f⟩ := AdjacentCycle.edge h
    obtain ⟨A,B,p⟩ := basinClear b o u
    obtain ⟨D,E,q⟩ := basinClear c r w
    refine ⟨z,v,A*D,B+E,g,?_⟩
    intro d hd e he M m N n U V
    apply RectMass.strict _ _ _ _ _ _ _ _ (p d (by omega) z M m U) (q e (by omega) v N n V)
    intro i _ j _ a l
    obtain ⟨s,t,hx,hy,x,y⟩ := f _ _ a.1 l.1
    exact ⟨a.2.1,l.2.1,s,t,hx,hy,x,y,a.2.2 s x,l.2.2 t y⟩
  · rintro ⟨z,v,C,L,g,q⟩
    let d := L+2
    have hd : L≤d := by unfold d; omega
    have a : 1<d := by unfold d; omega
    have b : d<2^d := Nat.lt_two_pow_self
    have h := q d hd d hd 0 (by omega) 0 (by omega) (fun _ => 0) (fun _ => 0)
    obtain ⟨i,_,j,_,_,_,s,t,hx,hy,x,y,_,_⟩ :=
      PairRetention.witness _ _ (Nat.pos_of_mul_pos_left (Nat.lt_of_le_of_lt (Nat.zero_le _) h))
    exact criterion (x:=2^d+i) (y:=2^d+j) (by omega) (by omega)
      ⟨s,t,hx,hy,by rw [x,y]; exact Nat.ne_of_lt g.2.2.2⟩

open OddCharge WordCover Classical StableEntry StableBasin FloorRoot EffectiveScale CrossScale Clock24

def StableSource (a B m d x : Nat) :=
  Base a x ∧ Selected x ∧ Falling B m x ∧ Guard a x ∧
  LongClear d x 1 (fun _ => a) ∧
  ∃ n, StableEntry.First a x n ∧ 3*d<n ∧
    (∀ t≥n, StableEntry.Floor a (run x t)) ∧
    ((∀ j, 0<j → run a j≠a) ↔ (run x n=a ∧ run x (n-1)=2*a)) ∧
    ((∃ j, 0<j ∧ run a j=a) ↔
      (3*a+1≤2*run x n ∧ (run x n%9=2 ∨ run x n%9=8)))

/-- A single root and a positive fraction of the shell, without requiring
pairwise separation among these sources. -/
theorem stableMass (e : ∃ x, 0<x ∧ ¬Converges x) :
    ∃ a C B L : Nat, Minimum a ∧ ∀ s≥L, ∀ m, 378*(B+m)≤s →
      ∃ d, s≤d ∧ d<s+2*C ∧
        2^d < 4*C*shell (StableSource a B m d) d := by
  obtain ⟨a,p,y,_⟩ := minimum e
  obtain ⟨c,L,g⟩ := StableDensity.baseDensity a (by omega) p.2.1
  refine ⟨a,2*c,88*c,L+2*c+11200000+a,p,?_⟩
  intro s h m w
  have t := ForwardFloors.retain (Base a) (fun _ z => z.2.1) c (88*c) (s+2*(2*c)) m
    (by unfold depth;omega) (Nat.le_of_lt Nat.lt_two_pow_self) (g _ (by omega))
  obtain ⟨d,l,b,r⟩ := selectShell _ _ _ t
  refine ⟨d,l,b,?_⟩
  have k := manyClear _ _ _ 1 (fun _ => a) (by omega) (by omega) (by omega) r
  apply Nat.lt_of_lt_of_le k
  apply Nat.mul_le_mul_left
  unfold shell tally
  apply HubVariance.mono
  intro i _
  have mono {P Q : Prop} (imp : P → Q) : bit P ≤ bit Q := by
    by_cases h : P
    · simp [bit,h,imp h]
    · simp [bit,h]
  apply mono
  rintro ⟨⟨u,v⟩,q⟩
  obtain ⟨sel,guard⟩ := StableDensity.selected p u
  obtain ⟨n,first⟩ := beginAt guard u.1
  have late : 3*d<n := by
    obtain ⟨j,eq⟩ := first.1.1
    exact Nat.lt_of_not_ge fun z => q.1 n z ⟨0,by decide,j,eq⟩
  have big : d<2^d := Nat.lt_two_pow_self
  exact ⟨u,sel,v,guard,q,n,first,late,stable guard first.1,
    (StableSplit.classify p u (by omega) first).2⟩

open Lean in
run_cmd do
  let env ← getEnv
  for n in #[`SharedDensity.stableMass, `StableSplit.classify,
      `SharedDensity.lateMass, `SharedDensity.basinClear, `RectMass.strict,
      `SharedDensity.lateRectangle, `ArmFamilies.cross,
      `SharedDensity.clearShell, `EffectiveScale.manyClear, `EffectiveScale.pairClear,
      `SharedDensity.cycleEffective, `SharedDensity.jointEffective,
      `SharedDensity.cycleKept, `PairPrune.retain,
      `SharedDensity.jointLanded, `JointPair.retain,
      `SharedDensity.pairLanded, `TimedPair.retain,
      `SharedDensity.scheduleLanded, `TimedSchedule.retain,
      `SharedDensity.scheduleOutside, `ScheduleShell.retain, `SharedDensity.afterLanding, `DeadlineTrace.combined,
      `PostLandingTrace.total, `ExitDeadline.schedule] do
    let some ci := env.find? n | throwError "Missing {n}"
    unless ci.isTheorem do throwError "Not a theorem {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {axs}"
    logInfo m!"Checked {n} {axs}"
end SharedDensity
