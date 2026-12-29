-- Lean 4.30.0-rc2. Lift a first-landing cluster to all rows of the original parent cells.
import StripRelayGrid
import IslandPortRatioRelayScale
namespace StripRelayGate
open ForestGateFamily GuardDualTable GuardLinkFlowReal Finset Classical
open IslandPortRatioDirectPack IslandPortRatioRelayAvoid IslandPortRatioRelayDrop
open IslandPortRatioGroupTrim IslandPortRatioGroupJoint IslandPortRatioGroupLayer
open IslandPortRatioFutureCode IslandPortRatioRelayMatch IslandPortRatioRelayRead
open GateTest Clock24 CrossScale FloorVisits StripRelayGrid StripNearTest
noncomputable section
variable {n c b t z : ℕ} {D : ℕ → Data n} {S V : Finset ℕ} {f : ℕ → ℕ} {F : ℕ → Key n}

def cut (n : ℕ) := 5849*height n/10000
def high (n : ℕ) := 5847*height n/10000
def middle (n : ℕ) := 58467*height n/100000
def pivot (n : ℕ) := 5846*height n/10000
set_option maxHeartbeats 110000
theorem room (a : 2^128≤n) :
    5*stop n≤cut n ∧ cut n≤IslandPortRatioRelayTop.top n ∧
    2^high n<IslandPortRatioRelayUnified.quota n (cut n) ∧
    stop n+height n/50000+middle n≤high n ∧ middle n≤cut n ∧
    0<middle n ∧ stop n≤pivot n ∧ pivot n+height n/50000+height n/20000≤middle n := by
  have y := StripRelayPace.small a
  have e := (StripRelayPace.sizes n).1
  have r := (StripRelayPace.sizes n).2.1
  have v := IslandPortRatioRelayScale.quotaBound a (b:=cut n) (by unfold cut;omega)
  clear a
  unfold high middle cut IslandPortRatioRelayTop.top pivot at *
  refine ⟨by omega,by omega,lt_of_le_of_lt ?_ v,by omega,by omega,by omega,by omega,by omega⟩
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem late (a : 2^128≤n) (p : b≤cut n) (h : StripRelayDeadline.Band n b t) :
    2*height n<t ∧ 1000*t<4820*height n := by
  have y := StripRelayPace.small a
  have e := (StripRelayPace.sizes n).1
  have r := (StripRelayPace.sizes n).2.1
  unfold cut at p
  obtain ⟨h1,h2⟩ := h
  have l : height n-b+b=height n := Nat.sub_add_cancel (by omega)
  have m := Nat.div_mul_le_self (5849*height n) 10000
  constructor
  · linarith only [h1,l,p,m,y,e]
  · linarith only [h2,l,y,e,Nat.zero_le b]

set_option maxHeartbeats 220000
theorem follow (a : 2^128≤n) (u : z∈shell n) (w : z∉IslandPortRatioRelayMask.blocked n)
    (p : stop n≤b) (q : b≤cut n) (h : t≤2*height n) :
    IslandPortRatioRelayRead.read b (run z t)=IslandPortRatioRelayRead.read b (endB n z) ∧
    2^b<run z t := by
  have h0 : b≤height n := by unfold cut at q;omega
  obtain ⟨i,_,L,_⟩ := IslandPortRatioRelayChain.every u w h0 p
  have d := (late a q (StripRelayDeadline.range a u w p h0 L)).1
  exact ⟨(suffix L (h.trans d.le)).trans (suffix L (by omega : height n≤ i)).symm,
    L.2.2 _ (h.trans_lt d)⟩

def Family (n b : ℕ) (D : ℕ → Data n) (V : Finset ℕ) (F : ℕ → Key n)
    (f : ℕ → ℕ) (S : Finset ℕ) :=
  ∀ l d,∃ t,StripRelayDeadline.Band n b t ∧ 2*height n<t ∧ 1000*t<4820*height n ∧
    ∃ z q,∀ i∈S,∀ x∈cell V F (F (f i)),
      Landing (2^b) (out (D x) l d) z t ∧ odds (out (D x) l d) t=q

theorem lift (a : 2^128≤n) (p : Pool D) (s : ∀ i<sizeN n,Stable (D i))
    (h : V⊆range (sizeN n)) (g : TogetherAt D V F) (e : ∀ i∈S,f i∈V)
    (lo : stop n≤b) (hi : b≤cut n) (r : Joint n b D f S) : Family n b D V F f S := by
  intro l d
  obtain ⟨t,T,z,q,Y⟩ := r l d
  obtain ⟨m,u⟩ := late a hi T
  refine ⟨t,T,m,u,z,q,?_⟩
  intro i I x X
  obtain ⟨A,B⟩ := IslandPortRatioGroupTrim.mem.mp X
  have E := g x A _ (e i I) B l d
  obtain ⟨L,Q⟩ := Y i I
  exact ⟨⟨(E t (by omega)).1.trans L.1,L.2.1,fun j J => by
    by_cases k : height n≤j
    · rw [(E j k).1];exact L.2.2 _ J
    have v := mem_range.mp (h A)
    exact (follow a (StripPoolFour.inside a (p.1 x v).1 l d) (s x v l d).2 lo hi
      (by omega : j≤2*height n)).2⟩,(E t (by omega)).2.trans Q⟩
#print axioms room
#print axioms late
#print axioms follow
#print axioms lift
end
end StripRelayGate
