import StripRelayTime
-- Lean 4.30.0-rc2. Uses the real first-landing screen of IslandPortRatioRelayMask.
namespace StripRelayDeadline
open ForestGateFamily IslandPortRatioRelayMask IslandPortRatioFutureTail
open Clock24 CrossScale GateTest FloorVisits Finset StripNearTest Classical
noncomputable section
variable {n z b t k i m r : ℕ}

open StripRelayPace IslandPortRatioRelayDrop IslandPortRatioRelayChain


theorem finalLeg (u : z∈shell n) (w : z∉blocked n) (l : b≤height n) (r : run z t≤2^b) :
    ∃ i,i≤t+5*b ∧ run z i≤2^stop n := by
  induction b using Nat.strong_induction_on generalizing t with
  | h b ih =>
    by_cases c : b≤stop n
    · exact ⟨t,by omega,r.trans (Nat.pow_le_pow_right (by decide) c)⟩
    obtain ⟨j,_,L,_,g⟩ := every u w l (by omega : stop n≤b)
    have m : j≤t := le_of_not_gt fun a => (L.2.2 t a).not_ge r
    obtain ⟨i,y,p⟩ := ih (4*b/5) (by omega) (by omega) g
    exact ⟨i,by omega,p⟩

def Band (n b t : ℕ) :=
  100000*(height n-b)≤20754*(t+6*step n) ∧
  83*t≤400*(height n-b)+498*step n

theorem range (a : 2^128≤n) (u : z∈shell n) (w : z∉blocked n)
    (p : stop n≤b) (l : b≤height n) (f : Landing (2^b) z (run z t) t) : Band n b t := by
  let c := max b (step n)
  have d := StripRelayPace.small a
  have h : step n≤c := le_max_right ..
  have e : c≤height n := max_le l (by omega)
  have q : b≤c := le_max_left ..
  have lo := StripRelayTime.slow u w h e (f.2.1.trans (Nat.pow_le_pow_right (by decide) q))
  obtain ⟨j,V,y⟩ := StripRelayTime.fast u w h e
  constructor
  · have g : height n-b≤height n-c+step n := by
      clear * - e h l;unfold c at *;omega
    linarith only [g,lo,Nat.zero_le (step n)]
  by_cases G : step n≤b
  · rw [show c=b from max_eq_left G] at y V
    have r : t≤j := le_of_not_gt fun s => (f.2.2 j s).not_ge y
    linarith only [r,V,Nat.zero_le (step n)]
  obtain ⟨i,I,g⟩ := finalLeg u w e y
  have r : t≤ i := le_of_not_gt fun s => (f.2.2 i s).not_ge
    (g.trans (Nat.pow_le_pow_right (by decide) p))
  have g0 : c=step n := max_eq_right (le_of_not_ge G)
  have b0 := Nat.sub_le_sub_left q (height n)
  linarith only [g0,b0,r,I,V]
#print axioms range
end
end StripRelayDeadline
