-- Lean 4.30.0-rc2. All columns share the same set of partners at every retained gate.
import StripRelayDeadline
import StripRelayBill
namespace StripRelayGrid
open ForestGateFamily GuardDualTable GuardLinkFlowReal Finset Classical
open IslandPortRatioDirectPack IslandPortRatioRelayAvoid IslandPortRatioFutureScale
open GateTest StripRelayDrop Clock24 CrossScale FloorVisits
noncomputable section
variable {n c r : ℕ} {D : ℕ → Data n} {S V : Finset ℕ} {f : ℕ → ℕ}


open StripRelayBill IslandPortRatioRelayDrop IslandPortRatioRelayChain
open StripRelayCode StripRelayArm
def Joint (n b : ℕ) (D : ℕ → Data n) (f : ℕ → ℕ) (A : Finset ℕ) :=
  ∀ l a,∃ t,StripRelayDeadline.Band n b t ∧ ∃ z q,∀ j∈A,
    Landing (2^b) (out (D (f j)) l a) z t ∧ odds (out (D (f j)) l a) t=q

def All (n c : ℕ) (D : ℕ → Data n) (f : ℕ → ℕ) (U : Finset ℕ) :=
  ∀ b,stop n≤b → b+height n/50000≤c → b≤height n → ∀ i∈U,
    ∃ A⊆U,i∈A ∧ 2^(c-(b+height n/50000))<A.card ∧ Joint n b D f A

theorem peers {α : Type} (Y : ℕ → α) (U : Finset ℕ) (i : ℕ) (I : i∈U) {m : ℕ}
    (h : m<(U.filter fun k => Y k=Y i).card) :
    ∃ A⊆U,i∈A ∧ m<A.card ∧ ∀ k∈A,Y k=Y i :=
  ⟨U.filter (fun k => Y k=Y i),filter_subset ..,mem_filter.mpr ⟨I,rfl⟩,h,fun _ J => (mem_filter.mp J).2⟩

theorem grid (a : 2^128≤n) (p : Pool D) (s : ∀ i<sizeN n,Stable (D i))
    (e : ∀ i∈S,f i<sizeN n) (h : 2^c<S.card) (l : 0<c) :
    ∃ U⊆S,2^(c-1)<U.card ∧ All n c D f U := by
  have ok i (I : i∈S) := (p.1 _ (e i I)).1
  have o (d : Index n c) i (I : i∈S) j k :
      ∃ t,StripRelayArm.Hit d.val.val (D (f i)) j k t := by
    have b := Nat.le_of_lt_succ d.val.isLt
    obtain ⟨t,T,L,_⟩ := every (StripPoolFour.inside a (ok i I) j k) (s _ (e i I) j k).2 b d.property.1
    exact ⟨t,T,by rw [low,min_eq_left b];exact L⟩
  choose! T v using o
  let Y := fun (d : Index n c) i => key d.val.val (D (f i)) (T d i)
  obtain ⟨U,u,m,g⟩ := StripRelayCore.core (κ:=fun d : Index n c => Key d.val.val n) S Y
    (fun d => 2^StripRelayBill.gain n c d.val.val) ((budget a l).trans_lt h)
  refine ⟨U,u,m,?_⟩
  intro b P K L i I
  have q : low b n=b := min_eq_left L
  let d : Index n c := ⟨⟨b,Nat.lt_succ_of_le L⟩,P,by change price n b≤c;rw [price,q];exact K⟩
  have card := g d i I
  have gd : StripRelayBill.gain n c d.val.val=c-(b+height n/50000) := by
    change c-(low b n+height n/50000)=_
    rw [q]
  rw [gd] at card
  obtain ⟨A,y0,y1,H0,M⟩ := peers (Y d) U i I card
  refine ⟨A,y0,y1,H0,?_⟩
  intro j k
  let t := T d i j k
  let z := out (D (f i)) j k
  have H : Landing (2^b) z (run z t) t := by
    rw [←q] -- only the threshold is independent of d
    exact (v d i (u I) j k).2
  have R := StripRelayDeadline.range a (StripPoolFour.inside a (ok i (u I)) j k)
      (s _ (e i (u I)) j k).2 P L H
  refine ⟨t,R,run z t,odds z t,?_⟩
  intro y J
  have e0 := y0 J
  have e1 := M y J
  have B := StripRelayCode.decode a (ok i (u I)) (ok y (u e0))
    (v d i (u I)) (v d y (u e0)) e1.symm
  obtain ⟨_,D0,h0,h1⟩ := B.2.2 j k
  refine ⟨?_,h1.symm⟩
  have F0 := D0.2
  change Landing (2^(low b n)) _ _ _ at F0
  rw [q,←h0] at F0
  exact F0
#print axioms grid
end
end StripRelayGrid
