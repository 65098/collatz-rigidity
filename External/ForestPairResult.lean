import ForestPairBudget
import ForestPairCount
import ForestPairMod
namespace ForestPairResult
open ForestOddLinear
open ForestOddGoodDegree
open ForestOddNetwork
open ForestGateFamily FloorVisits Clock24 CrossScale Finset Filter GateTest
open ForestOddTight IslandPortRatioRelayDrop

def Fits (s p m M z w : ℕ) :=
  ∃ e : ℕ,e%2=1 ∧ 3*(3^m*(M-1)+e+(3^m-2^m))≤2^s*m ∧
    (Nat.ModEq (3^p) (2^s*z) (2^s*w+e) ∨ Nat.ModEq (3^p) (2^s*w) (2^s*z+e))

def limit (s m M : ℕ) := 2^s*m/3-(3^m*(M-1)+(3^m-2^m))

theorem count {s p m M z : ℕ} {V : Finset ℕ} (h : ∀ w∈V,Fits s p m M z w) :
    (V.image fun w=>w%3^p).card ≤ 2*((limit s m M+1)/2) := by
  apply ForestPairCount.count (s:=s) (z:=z)
  intro w W
  obtain ⟨e,E,L,R⟩ := h w W
  exact ⟨e,by unfold limit;omega,E,R⟩

def Split (n : ℕ) :=
  let r := height n/3
  let a := gate n
  let loss := 41*height n/1000000
  ∃ W : Finset ℕ,2^(r+a-40*height n/1000000)<2*W.card ∧
    ∃ t≤5*height n,∃ q z,∃ u≤t,∃ p,
      Set.InjOn (fun x => (x%2^r,run x u)) W ∧
      (∀ x∈W,x≤2^(IslandPortRatioRelayTop.top n) ∧ Landing (2^(stop n)) x z t ∧
        odds x t=q ∧ Landing (2^a) x (run x u) u ∧ odds x u=p ∧
        Landing (2^(stop n)) (run x u) z (t-u) ∧ odds (run x u) (t-u)=q-p ∧
        2^(a-loss)≤(W.filter fun y => y%2^r=x%2^r).card ∧
        2^(r-loss)≤(W.filter fun y => run y u=run x u).card) ∧
      ∀ x∈W,∃ v≤2^a,v≠run x u ∧ ∃ A⊆W,2^(r-87*height n/1000000)<A.card ∧
        Set.InjOn (fun y => y%2^r) A ∧
        ∃ f : ℕ → ℕ,∃ m,
          (∀ y∈A,f y∈W ∧ run y u=run x u ∧ run (f y) u=v ∧ (Far n t q z y (f y) ∧ height n/1000<(ForestOddDistance.diff y (f y) u p).card ∧ y%2^(35*height n/100)≠f y%2^(35*height n/100) ∧ height n/1000<(ForestReturnHamming.mism y (f y) u).card) ∧
            odds y r=m ∧ odds (f y) r=m ∧ ∀ j<r,run (f y) j%2=run y j%2) ∧
          (∀ y∈A,∀ w∈A,y+f w=w+f y ∧ run y r+run (f w) r=run w r+run (f y) r) ∧
          ((∀ y∈A,Many n t q y (f y)) ∨ (∀ y∈A,Many n t q (f y) y)) ∧
          (∀ y∈A,ForestReturnMotion.Motion y (f y) u) ∧
          ∃ d,r≤d ∧ d<35*height n/100 ∧ d<u ∧
            (∀ y∈A,y%2^d=f y%2^d ∧ run y d%2≠run (f y) d%2) ∧
            ∃ C⊆A,2^(r-88*height n/1000000)<C.card ∧
              ∃ k,height n/10≤k ∧ (∀ y∈C,odds y d=k) ∧
                (∀ y∈C,∀ w∈C,run y d+run (f w) d=run w d+run (f y) d) ∧
                2^(8*height n/100)<2*(C.image fun y=>(run (f y) (d+1):ℤ)-(run y (d+1):ℤ)).card ∧
                2^(8*height n/100)<(C.image fun y=>run y d).card ∧
                3^(p-k)*((C.image fun y=>run y d).card-1)≤2^(u-d)*(p-k) ∧
                19*((p-k)/12)+79*height n/1000≤u-d ∧
                Fits (u-d) p (p-k) (C.image fun y=>run y d).card (run x u) v ∧
                ∀ i∈C,∃ e : ℕ,e%2=1 ∧
                  2^d*e=Nat.dist (2^u*run x u+3^p*f i) (2^u*v+3^p*i) ∧
                  3*(3^(p-k)*((C.image fun y=>run y d).card-1)+e+(3^(p-k)-2^(p-k)))≤2^(u-d)*(p-k)

theorem paired {n : ℕ} (S : ForestReturnResult.Split n) : Split n := by
  obtain ⟨W,B,t,T,q,z,u,U,p,P,L,H⟩ := S
  unfold Split
  intro r a loss
  refine ⟨W,B,t,T,q,z,u,U,p,P,L,?_⟩
  intro x X
  obtain ⟨v,b,ne,A,D,M,J,f,m,F,G,O,Y,d,l,g,e,R,C,c,N,k,K,Q,eq,jump,large,cap,clk⟩ := H x X
  refine ⟨v,b,ne,A,D,M,J,f,m,F,G,O,Y,d,l,g,e,R,C,c,N,k,K,Q,eq,jump,large,cap,clk,?_⟩
  have left (i) (I : i∈C) : Landing (2^a) i (run x u) u ∧ odds i u=p ∧ odds i d=k := by
    have V := L i (D (c I))
    rw [←(F i (c I)).2.1]
    exact ⟨V.2.2.2.1,V.2.2.2.2.1,Q i I⟩
  have right (i) (I : i∈C) : Landing (2^a) (f i) v u ∧ odds (f i) u=p ∧ i%2^d=f i%2^d ∧
      run i d%2≠run (f i) d%2 := by
    have V := L _ (F i (c I)).1
    rw [←(F i (c I)).2.2.1]
    exact ⟨V.2.2.2.1,V.2.2.2.2.1,R i (c I)⟩
  have pay (i) (I : i∈C) := ForestPairBudget.budget I e (eq i I) left right
  constructor
  · obtain ⟨i,I⟩ := card_pos.mp ((Nat.two_pow_pos _).trans N)
    obtain ⟨h,o,_,v1⟩ := pay i I
    exact ⟨_,o,v1,ForestPairMod.residue (R i (c I)).1 (Q i I) e.le h⟩
  intro i I
  exact ⟨_,(pay i I).2⟩

theorem forced (bad : ∃ x,0<x ∧ ¬Converges x) :
    ∃ᶠ n in atTop,2^128≤n ∧ Split n :=
  (ForestReturnResult.forced bad).mono fun _ h => ⟨h.1,paired h.2⟩

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestPairResult.count, #[`ForestPairCount.count]),
      (`ForestPairResult.paired, #[`ForestPairBudget.budget,`ForestPairMod.residue]),
      (`ForestPairResult.forced, #[`ForestReturnResult.forced,`ForestPairResult.paired])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestPairResult
