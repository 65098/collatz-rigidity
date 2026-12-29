import StripRelayClock
import IslandPortRatioRelayChain
-- Lean 4.30.0-rc2. Uses the real first-landing screen of IslandPortRatioRelayMask.
namespace StripRelayLocal
open ForestGateFamily IslandPortRatioRelayMask IslandPortRatioFutureTail
open Clock24 CrossScale GateTest FloorVisits Finset StripNearTest Classical GuardClockTail
noncomputable section
variable {n z b t k i m r : ℕ}

open StripRelayClock
theorem nearby (u : z∈shell n) (w : z∉blocked n) (h : t≤5*height n)
    (v : ∀ a≤t,2^(width n+r)<run z a) :
    ∃ b m i, m+i=t ∧ i<width n ∧ width n+r<b ∧ b≤height n ∧
      Landing (2^b) z (run z m) m ∧ clean n b (run z m) := by
  obtain ⟨b,⟨a,A,R⟩,f⟩ := FloorUnion.least (P:=fun b => ∃ a≤t,run z a≤2^b)
    ⟨height n,0,Nat.zero_le _,(mem_Ioc.mp u).2⟩
  have l := f (height n) ⟨0,Nat.zero_le _,(mem_Ioc.mp u).2⟩
  have d := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp ((v a A).trans_le R)
  obtain ⟨m,p,g⟩ := FloorUnion.least (P:=fun j => run z j≤2^b) ⟨a,R⟩
  have s := (g a R).trans A
  have L : Landing (2^b) z (run z m) m :=
    ⟨rfl,p,fun j k => lt_of_not_ge fun e => k.not_ge (g j e)⟩
  have y := IslandPortRatioRelayChain.normal u w l (by omega) L (s.trans h)
  refine ⟨b,m,t-m,Nat.add_sub_of_le s,?_,d,l,L,y⟩
  by_contra! o
  have k := fall y (by omega) p
  rw [←shifted] at k
  have := f (b-1) ⟨m+width n,by omega,k⟩
  omega

theorem error (u : z∈shell n) (w : z∉blocked n) (h : t≤5*height n)
    (v : ∀ a≤t,2^(width n+r)<run z a) :
    ∃ i<width n, |dev (run z t) r|≤radius (i+r) (level n)+radius i (level n) := by
  obtain ⟨b,m,i,e,I,B,_,_,c⟩ := nearby u w h v
  refine ⟨i,I,?_⟩
  have d : dev (run z t) r=dev (run z m) (i+r)-dev (run z m) i := by
    rw [←e,shifted]
    unfold dev
    rw [ChargeLanding.splitOdds]
    push_cast
    ring
  rw [d]
  exact (abs_sub ..).trans (add_le_add (c _ (by omega)) (c _ (by omega)))

theorem localOdds (u : z∈shell n) (w : z∉blocked n) (h : t≤5*height n)
    (v : ∀ a≤t,2^(width n+r)<run z a) (p : width n≤r) :
    13*r ≤ 32*odds (run z t) r ∧ 32*odds (run z t) r ≤ 19*r := by
  obtain ⟨i,l,q⟩ := error u w h v
  have f := abs_le.mp (q.trans (add_le_add (bound (show width n≤r+r by omega)
    (show i+r≤r+r by omega)) (bound p (by omega))))
  unfold dev at f
  push_cast at f
  exact_mod_cast (show 13*(r:ℝ) ≤ 32*odds (run z t) r ∧ 32*(odds (run z t) r:ℝ) ≤ 19*r by
    constructor <;> linarith)
#print axioms nearby
#print axioms error
#print axioms localOdds
end
end StripRelayLocal
