import ForestTriEarlyResult
import DensityTargets

namespace JointCapacityGoal
open ForestTriSimultaneous
open ForestTriTreeFork
open ForestTreeWeight ForestTreeSum
open ForestDeltaError ForestDeltaResidue ForestGateFamily Clock24 CrossScale GateTest ForestOddTight FloorVisits Filter Finset ForestTwinShift

def limit (n : ℕ) := 2^(gate n-186*height n/1000000)

/-- Expose the witness set of Rich without imposing its desired lower bound. -/
def Admits (n : ℕ) (B : Finset ℕ) : Prop :=
  let r := height n/3
  let a := gate n
  ∃ i<2^r,∃ j<2^r,2^(r-44*height n/1000000)≤Nat.dist i j ∧
    2^(15*height n/100)≤Nat.dist (run i r) (run j r) ∧
    ∃ k≤r,r≤2*k+height n/25 ∧ odds i r=k ∧ odds j r=k ∧ ∃ s≥53*height n/100,a+7*height n/100≤s ∧
    ∃ l≤s,∃ d≤height n/50,0<d ∧ r+s+d≤5*height n ∧ ∃ m,
    let X := fun q => run i r+3^k*q
    let Y := fun q => run j r+3^k*q
    let Z := fun q => run (X q) s
    let f := fun q => run (Z q) d
    ∃ A:Finset ℕ,2^(a-89*height n/1000000)<A.card ∧ Set.InjOn f A ∧
      (∀ q∈A,q<2^a ∧ Meet (X q) (Y q) s l ∧ Landing (2^a) (Z q) (f q) d ∧
        odds (Z q) d=m ∧ Z q%3=2 ∧
        Landing (2^a) (X q) (f q) (s+d) ∧ Landing (2^a) (Y q) (f q) (s+d)) ∧
      ∃ e<2^(90*height n/1000000),100*height n<e ∧ ∃ z:ℕ,e≤16*z ∧
        let c := (2:ℤ)^(s+d)*z-3^(l+m+k)*(e:ℤ)
        c≠0 ∧ ∃ W⊆A,2^(a-181*height n/1000000)<W.card ∧
          W.card≤(joint d m z).card*((2^(a-1)-1)/3^(m+1)+1) ∧
          (∀ q∈W,q+e∈A ∧ f (q+e)=f q+z ∧
            err (X (q+e)) (s+d) (l+m)-err (X q) (s+d) (l+m)=c ∧
            err (Y (q+e)) (s+d) (l+m)-err (Y q) (s+d) (l+m)=c) ∧
          let g := fun q => err (X q) (s+d) (l+m)
          ∃ b,b+28≤a/4 ∧ ∃ V⊆W,2^(a-183*height n/1000000)<V.card ∧
            (∀ q∈V,∀ u<28,let j := b+u
                full W j q ∧ full (W.image f) j (f q) ∧
                ∀ v:ℕ,v<16 → ∃ w∈W,g w%(16:ℤ)^(j+1)=g q%(16:ℤ)^j+(16:ℤ)^j*v) ∧
            height n/5≤l ∧
            let arms : Fin 4 → ℕ → ℕ := ![X,Y,fun q=>X (q+e),fun q=>Y (q+e)]
            (∃ i k:Fin 4,i≠k ∧ B ⊆ V ∧
              ∀ q∈B,∃ J:Finset ℕ,height n/100≤J.card ∧
                ∀ j∈J,Layer n (s+d) V f arms i k q j) ∧
            ∀ a q, q∈V → ∀ v∈V,∀ u,height n/50<u → ForestTriTwinHit.alt f q u v →
              ForestTriShared.change (arms a) q u (s+d) v →
              ∃ i<s,0<odds (arms a q) i ∧ odds (run (arms a q) i) (s+d-i)=u ∧
                ∃ b,i≤b ∧ b<s ∧ run (arms a v) b%2≠run (arms a q) b%2

theorem excess (n : ℕ) :
    ForestTriEarlyResult.Family n ↔ ∃ B, Admits n B ∧ limit n < B.card := by
  constructor
  · rintro ⟨i,I,j,J,D,E,k,K,L,Oi,Oj,s,S,G,l,O,d,H,P,T,m,A,R,fi,M,e,w,v,z,ZL,N,W,sub,big,C,U,b,bh,V,VW,VB,F,lo,⟨a,c,h,B,Q,u,g⟩,early⟩
    exact ⟨B,⟨i,I,j,J,D,E,k,K,L,Oi,Oj,s,S,G,l,O,d,H,P,T,m,A,R,fi,M,e,w,v,z,ZL,N,W,sub,big,C,U,b,bh,V,VW,VB,F,lo,⟨a,c,h,Q,g⟩,early⟩,u⟩
  · rintro ⟨B,⟨i,I,j,J,D,E,k,K,L,Oi,Oj,s,S,G,l,O,d,H,P,T,m,A,R,fi,M,e,w,v,z,ZL,N,W,sub,big,C,U,b,bh,V,VW,VB,F,lo,⟨a,c,h,Q,g⟩,early⟩,u⟩
    exact ⟨i,I,j,J,D,E,k,K,L,Oi,Oj,s,S,G,l,O,d,H,P,T,m,A,R,fi,M,e,w,v,z,ZL,N,W,sub,big,C,U,b,bh,V,VW,VB,F,lo,⟨a,c,h,B,Q,u,g⟩,early⟩

theorem crude {n B} (p : Admits n B) : B.card ≤ 2^gate n := by
  obtain ⟨i,I,j,J,D,E,k,K,L,Oi,Oj,s,S,G,l,O,d,H,P,T,m,A,R,fi,M,e,w,v,z,ZL,N,W,sub,big,C,U,b,bh,V,VW,VB,F,lo,⟨a,c,h,Q,g⟩,early⟩ := p
  have t : B ⊆ range (2^gate n) := fun q y => mem_range.mpr (M q (sub (VW (Q y)))).1
  exact (card_le_card t).trans (card_range _).le

/-- A sufficient upper bound. It is not asserted here. -/
def Bound := ∀ᶠ n in atTop, ∀ B, Admits n B → B.card ≤ limit n

theorem sufficient (p : Bound) : DensityTargets.ZeroLower := by
  apply DensityTargets.criterion.mpr
  intro x h
  by_contra e
  obtain ⟨n,⟨_,f⟩,u⟩ := ((ForestTriEarlyResult.forced ⟨x,h,e⟩).and_eventually p).exists
  obtain ⟨B,a,g⟩ := (excess n).mp f
  exact g.not_ge (u B a)

theorem sameLabel {x y s l : ℕ} (h : Meet x y s l) :
    Converges x ↔ Converges y := by
  unfold Converges
  rw [WordCover.reach x s, WordCover.reach y s,h.2.2.1]

def pairLimit (n : ℕ) := 2^(gate n-89*height n/1000000)

def Pair (n : ℕ) (A : Finset ℕ) : Prop :=
  let r := height n/3
  let a := gate n
  ∃ i<2^r,∃ j<2^r,2^(r-44*height n/1000000)≤Nat.dist i j ∧
    2^(15*height n/100)≤Nat.dist (run i r) (run j r) ∧
    ∃ k≤r,r≤2*k+height n/25 ∧ odds i r=k ∧ odds j r=k ∧ ∃ s≥53*height n/100,a+7*height n/100≤s ∧
    ∃ l≤s,∃ d≤height n/50,0<d ∧ r+s+d≤5*height n ∧ ∃ m,
    let X := fun q => run i r+3^k*q
    let Y := fun q => run j r+3^k*q
    let Z := fun q => run (X q) s
    let f := fun q => run (Z q) d
    Set.InjOn f A ∧
      (∀ q∈A,q<2^a ∧ Meet (X q) (Y q) s l ∧ Landing (2^a) (Z q) (f q) d ∧
        odds (Z q) d=m ∧ Z q%3=2 ∧
        Landing (2^a) (X q) (f q) (s+d) ∧ Landing (2^a) (Y q) (f q) (s+d))

theorem collapse {n : ℕ} (h : 2^128 ≤ n) :
    (∃ B, Admits n B ∧ limit n < B.card) ↔
      ∃ A, Pair n A ∧ pairLimit n < A.card := by
  rw [←excess]
  constructor
  · rintro ⟨i,I,j,J,D,E,k,K,L,Oi,Oj,s,S,G,l,O,d,H,P,T,m,A,B,fi,R,_⟩
    exact ⟨A,⟨i,I,j,J,D,E,k,K,L,Oi,Oj,s,S,G,l,O,d,H,P,T,m,fi,R⟩,B⟩
  rintro ⟨A,⟨i,I,j,J,D,E,k,K,L,Oi,Oj,s,S,G,l,O,d,H,P,T,m,fi,R⟩,B⟩
  apply ForestTriEarlyResult.family
  apply ForestTriJointResult.family h
  apply ForestTriTreeJoint.family h
  apply ForestTreeJoint.family h
  apply ForestDeltaResult.family h
  obtain ⟨e,w,v,many⟩ := ForestRangePairs.pairs h (fun q V => (R q V).1) B
  refine ⟨i,I,j,J,D,E,k,K,L,Oi,Oj,s,S,G,l,O,d,H,P,T,m,A,B,fi,R,e,w,v,many,?_⟩
  intro q U V
  exact ForestRangeDisjoint.disjoint (R q U).2.1 (R _ V).2.1
    (fun a => (show q≠q+e by omega) (fi U V a))

theorem half {n A} (p : Pair n A) :
    A.card ≤ 2^gate n - 2^gate n / 2 := by
  obtain ⟨i,I,j,J,D,E,k,K,L,Oi,Oj,s,S,G,l,O,d,H,P,T,m,fi,R⟩ := p
  let f := fun q => run (run (run i (height n/3)+3^k*q) s) d
  have sub : A.image f ⊆ Ioc (2^gate n / 2) (2^gate n) := by
    intro y Y
    obtain ⟨q,U,rfl⟩ := mem_image.mp Y
    obtain ⟨_,_,a,b,c,_⟩ := R q U
    have z := (ForestPathImage.hit P a b c).1
    change 2^gate n < 2 * f q at z
    exact mem_Ioc.mpr ⟨by omega,a.2.1⟩
  have t := card_le_card sub
  rwa [card_image_of_injOn fi,Nat.card_Ioc] at t

def PairBound := ∀ᶠ n in atTop, ∀ A, Pair n A → A.card ≤ pairLimit n

theorem equivalent : Bound ↔ PairBound := by
  constructor
  · intro g
    filter_upwards [g,eventually_ge_atTop (2^128)] with n u h A p
    by_contra! e
    obtain ⟨B,q,t⟩ := (collapse h).mpr ⟨A,p,e⟩
    exact t.not_ge (u B q)
  intro g
  filter_upwards [g,eventually_ge_atTop (2^128)] with n u h B p
  by_contra! e
  obtain ⟨A,q,t⟩ := (collapse h).mp ⟨B,p,e⟩
  exact t.not_ge (u A q)

theorem fromPair (p : PairBound) : DensityTargets.ZeroLower := sufficient (equivalent.mpr p)

open Lean in
run_cmd do
  let env ← getEnv
  for (n,deps) in #[
    (`JointCapacityGoal.excess, #[`JointCapacityGoal.Admits,`ForestTriEarlyResult.Family]),
    (`JointCapacityGoal.crude, #[`JointCapacityGoal.Admits]),
    (`JointCapacityGoal.sameLabel, #[`WordCover.reach]),
    (`JointCapacityGoal.sufficient, #[`ForestTriEarlyResult.forced,`JointCapacityGoal.excess]),
    (`JointCapacityGoal.collapse, #[`ForestTriEarlyResult.family,`ForestTriJointResult.family,
      `ForestTriTreeJoint.family,`ForestTreeJoint.family,`ForestDeltaResult.family,`ForestRangePairs.pairs]),
    (`JointCapacityGoal.half, #[`ForestPathImage.hit]),
    (`JointCapacityGoal.equivalent, #[`JointCapacityGoal.collapse]),
    (`JointCapacityGoal.fromPair, #[`JointCapacityGoal.sufficient,`JointCapacityGoal.equivalent])] do
    let some ci := env.find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep} for {n}"
    logInfo m!"Checked {n} {axs}"
end JointCapacityGoal
