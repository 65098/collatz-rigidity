-- Lean 4.30.0-rc2. Select a common first landing at the bottom, then prune all intermediate gates.
import StripRelayGate
namespace StripRelayStack
open ForestGateFamily GuardDualTable GuardLinkFlowReal Finset Classical
open IslandPortRatioDirectPack IslandPortRatioRelayAvoid IslandPortRatioRelayDrop
open IslandPortRatioGroupTrim IslandPortRatioGroupJoint IslandPortRatioGroupLayer
open IslandPortRatioFutureCode IslandPortRatioRelayMatch IslandPortRatioRelayRead
open GateTest Clock24 CrossScale FloorVisits StripRelayGrid StripNearTest
noncomputable section
variable {n c b t z : ℕ} {D : ℕ → Data n} {S V : Finset ℕ} {f : ℕ → ℕ} {F : ℕ → Key n}

open StripRelayGate
def Stack (n : ℕ) (D : ℕ → Data n) (V : Finset ℕ) (F : ℕ → Key n)
    (f : ℕ → ℕ) (S : Finset ℕ) :=
  Family n (stop n) D V F f S ∧
  ∀ b,stop n≤b → b+height n/50000≤middle n → ∀ i∈S,
    ∃ A⊆S,i∈A ∧ 2^(middle n-(b+height n/50000))<A.card ∧ Family n b D V F f A

theorem stack (a : 2^128≤n) (p : Pool D) (s : ∀ i<sizeN n,Stable (D i))
    (h : V⊆range (sizeN n)) (g : TogetherAt D V F) (e : ∀ i∈S,f i∈V)
    (d : 2^high n<S.card) :
    ∃ U⊆S,2^(middle n-1)<U.card ∧ Stack n D V F f U := by
  obtain ⟨_,_,_,u,v,w,_,_⟩ := room a
  have l : cut n≤height n := by unfold StripRelayGate.cut;omega
  have E i (I : i∈S) := mem_range.mp (h (e i I))
  obtain ⟨T,x,y,r⟩ := grid a p s E d (by omega)
  obtain ⟨i,I⟩ := card_pos.mp ((Nat.two_pow_pos _).trans y)
  have m : high n≤height n := by unfold high;omega
  obtain ⟨A,b,_,z,J⟩ := r (stop n) le_rfl (by omega) (by omega) i I
  have B := b.trans x
  have count : 2^middle n<A.card := lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by omega)) z
  obtain ⟨U,t,M,Y⟩ := grid a p s (fun i H => E i (B H)) count w
  have f0 := t.trans B
  refine ⟨U,f0,M,lift a p s h g (fun i H => e i (f0 H)) le_rfl (by omega) ?_,?_⟩
  · intro j k
    obtain ⟨o,O,Z,q,H⟩ := J j k
    exact ⟨o,O,Z,q,fun i G => H i (t G)⟩
  intro j lo hi i G
  obtain ⟨P,p0,I,r0,Y0⟩ := Y j lo hi (by omega) i G
  exact ⟨P,p0,I,r0,lift a p s h g (fun i H => e i (f0 (p0 H))) lo (by omega) Y0⟩

theorem narrow (a : 2^128≤n) (t : ℕ) (L : StripRelayDeadline.Band n (pivot n) t) :
    2001*height n<1000*t ∧ 1000*t<2002*height n := by
  have y := StripRelayPace.small a
  have e := (StripRelayPace.sizes n).1
  have k : 5846*height n < (pivot n+1)*10000 := by
    unfold pivot
    rw [mul_comm _ 10000];exact Nat.lt_mul_div_succ _ (by decide : 0<10000)
  have m : pivot n*10000≤5846*height n := Nat.div_mul_le_self .. 
  obtain ⟨h1,h2⟩ := L
  have l : height n-pivot n+pivot n=height n := Nat.sub_add_cancel (by unfold pivot;omega)
  constructor <;> linarith only [k,m,h1,h2,y,e,l]
#print axioms stack
#print axioms narrow
end
end StripRelayStack
