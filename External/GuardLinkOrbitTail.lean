-- Lean 4.30.0-rc2. A moving interior block on either genuine arm.
import GuardLinkOrbitExact
import ForestQuietClock
namespace GuardLinkOrbitTail
open ForestGateFamily FloorVisits CrossScale Clock24 GuardDualTable StripPoolAfter
open GuardLinkFlowReal Finset
variable {n x z t k : ℕ}
theorem enough {h : ℕ} (a : 2^128≤n) (s : (n+1)^6+1 ≤ h)
    (f : ¬IslandLadderMass.exceptional h x)
    (u : 3^odds x t*2^h ≤ 2^t*2^height n) : 2*height n≤odds x t := by
  have b : h≤t+height n := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    rw [pow_add]
    exact (Nat.le_mul_of_pos_left _ (by positivity : 0<3^odds x t)).trans u
  have w := Nat.le_self_pow (by decide : 6≠0) (n+1)
  unfold height at *
  unfold IslandLadderMass.exceptional at f
  obtain ⟨i,p,y,r⟩ := IslandLadder.ladder f 250 (by omega)
  have e := IslandPortOddFloor.length (k:=250*(h/2048))
    (show IslandRestart.First 0 x 0 by simp [IslandRestart.First,IslandRestart.Hit,odds])
    (by simpa using p : IslandRestart.First (0+250*(h/2048)) x i)
  have m := IslandPortOddFloor.mono (x:=x) (show i≤t by omega)
  omega

theorem cut (h : k≤odds x t) : ∃ i d,i+d=t ∧ odds (run x i) d=k := by
  suffices ∀ j≤odds x t, ∃ i≤t,odds x i=j by
    obtain ⟨i,p,q⟩ := this (odds x t-k) (by omega)
    have r := ChargeLanding.splitOdds x i (t-i)
    rw [Nat.add_sub_of_le p] at r
    exact ⟨i,t-i,by omega,by omega⟩
  clear h
  induction t with
  | zero => simp [odds]
  | succ t ih =>
    intro j m
    by_cases l : j≤odds x t
    · obtain ⟨i,p,q⟩ := ih _ l
      exact ⟨i,by omega,q⟩
    exact ⟨t+1,le_rfl,by rw [odds] at m ⊢;omega⟩

def Tail (n k x z d : ℕ) := Landing (2^height n) x z d ∧ odds x d=k
theorem land (L : Landing (2^height n) x z t) (h : k≤odds x t) :
    ∃ i d,i+d=t ∧ Tail n k (run x i) z d := by
  obtain ⟨i,d,rfl,e⟩ := cut h
  refine ⟨i,d,rfl,⟨by rw [←shifted,L.1],L.2.1,?_⟩,e⟩
  intro j J
  rw [←shifted]
  exact L.2.2 _ (by omega)

theorem realTail (a : 2^128≤n) {D : GuardDualTable.Data n} (p : Ok D) (j : Fin (n+1))
    (b : Bool) (h : k≤2*height n) :
    ∃ i d,i+d=clock D j b ∧ Tail n k (run (source D j b) i) (out D j b) d := by
  classical
  obtain ⟨⟨s,_⟩,u,_⟩ := p.2 j
  apply land (data a p j b).2.1
  apply h.trans
  cases b
  · exact enough a s (mem_filter.mp (mem_filter.mp u).1).2 (ForestCoreSlope.left a p j).2
  exact enough a s (mem_filter.mp u).2 (ForestCoreSlope.right a p j).2
#print axioms realTail
end GuardLinkOrbitTail
