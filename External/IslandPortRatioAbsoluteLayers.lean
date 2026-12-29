-- Lean 4.30.0-rc2. At every level up to floor(2.9B) every arm has a real suffix.
import IslandPortRatioAbsoluteApart
namespace IslandPortRatioAbsoluteLayers
open GuardDualFuture ForestGateFamily GuardDualTable StripPoolAfter StripPoolClock
open StripNearTest StripPoolDynamic StripPoolVisit FloorVisits CrossScale Clock24 Finset Classical
open IslandPortRatioAbsoluteWindow GuardDualSlope
noncomputable section
variable {n x t z q : ℕ}
def levels (n : ℕ) := 29*height n/10
theorem enough {h : ℕ} (a : 2^128≤n) (s : (n+1)^6+1 ≤ h)
    (f : ¬IslandLadderMass.exceptional h x) (l : GuardPackShape.base n<t) :
    levels n≤odds x t ∨ (n+2)^6<h := by
  have b := Nat.le_self_pow (by decide : 6≠0) (n+1)
  have d := (IslandPortRatioFine.room a).2
  unfold IslandPortRatioPoolWord.bits IslandPortRatioPoolWord.cut at d
  have c : height n≤(n+1)^6 := Nat.div_le_self _ _
  unfold IslandLadderMass.exceptional at f
  obtain ⟨i,p,y,r⟩ := IslandLadder.ladder f 330 (by omega)
  have e := IslandPortOddFloor.length (k:=330*(h/2048))
    (show IslandRestart.First 0 x 0 by simp [IslandRestart.First,IslandRestart.Hit,odds])
    (by simpa using p : IslandRestart.First (0+330*(h/2048)) x i)
  unfold GuardPackShape.base at l
  by_cases u : (n+2)^6<h
  · exact Or.inr u
  have m := IslandPortOddFloor.mono (x:=x) (show i≤t by unfold height at *;omega)
  left;unfold levels height;omega
theorem add (x i j : ℕ) : odds x (i+j)=odds x i+odds (run x i) j := by
  induction j with
  | zero => simp [odds]
  | succ j ih => rw [←Nat.add_assoc,odds,ih,shifted,odds];omega
theorem pick (g : q≤odds x t) : ∃ i≤t,odds x i=q := by
  induction t with
  | zero => exact ⟨0,le_rfl,by rw [odds] at *;omega⟩
  | succ t ih =>
    by_cases e : q=odds x (t+1)
    · exact ⟨_,le_rfl,e.symm⟩
    rw [odds] at e g
    obtain ⟨i,u,w⟩ := ih (by omega)
    exact ⟨i,by omega,w⟩
theorem tail (p : Landing (2^height n) x z t) (m : t≤M n) (s : q≤odds x t) :
    ∃ i≤t,odds (run x i) (t-i)=q ∧ 2^(M n-(t-i))*run x i∈win n z q := by
  obtain ⟨i,u,w⟩ := pick (Nat.sub_le (odds x t) q)
  have b := add x i (t-i)
  rw [Nat.add_sub_of_le u] at b
  have o : odds (run x i) (t-i)=q := by omega
  exact ⟨i,u,o,here (suffix p u) ((Nat.sub_le ..).trans m) o⟩
theorem all {D : Data n} (a : 2^128≤n) (o : Ok D) (j : Fin (n+1)) (b : Bool)
    (s : q≤levels n) : (win n (out D j b) q).Nonempty := by
  obtain ⟨⟨u,v⟩,g,l,r,h,t,_⟩ := o.2 j
  obtain ⟨p,d⟩ := ForestQuietClock.long a o j
  cases b
  · have e := (enough a u (mem_filter.mp (mem_filter.mp g).1).2 p).resolve_right v.not_gt
    obtain ⟨i,_,_,w⟩ := tail l (by unfold M;omega) (s.trans e)
    exact ⟨_,w⟩
  have e := (enough a u (mem_filter.mp g).2 d).resolve_right v.not_gt
  obtain ⟨i,_,_,w⟩ := tail r (by unfold M;omega) (s.trans e)
  exact ⟨_,w⟩
#print axioms all
end
end IslandPortRatioAbsoluteLayers
