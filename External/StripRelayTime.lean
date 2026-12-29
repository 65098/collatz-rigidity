import StripRelayPace
-- Lean 4.30.0-rc2. Uses the real first-landing screen of IslandPortRatioRelayMask.
namespace StripRelayTime
open ForestGateFamily IslandPortRatioRelayMask IslandPortRatioFutureTail
open Clock24 CrossScale GateTest FloorVisits Finset StripNearTest Classical
noncomputable section
variable {n z b t k i m r : ℕ}

open StripRelayPace IslandPortRatioRelayDrop IslandPortRatioRelayChain

theorem advance {D G : ℕ} (e : 1≤D ∧ stop n≤D ∧ 400*G=83*D)
    (fall : ∀ {b z : ℕ},clean n b z → D≤b → z≤2^b → run z D≤2^(b-G)) (u : z∈shell n) (w : z∉blocked n) (p : D≤b) (l : b≤height n) :
    ∃ t,83*t≤400*(height n-b)+83*D ∧ run z t≤2^b := by
  generalize hv : height n-b=v
  induction v using Nat.strong_induction_on generalizing b with
  | h v ih =>
    by_cases g : v=0
    · have E : b=height n := by omega
      exact ⟨0,by omega,by rw [E];exact (mem_Ioc.mp u).2⟩
    let c := min (height n) (b+G)
    have y : b<c := by unfold c;omega
    have L : c≤height n := min_le_left ..
    obtain ⟨i,_,M,R,_⟩ := every u w L (by omega : stop n≤c)
    have f : 83*i+83*D≤400*v+83*D := by
      by_cases a : c=height n
      · have H : i=0 := by
          by_contra! d
          have h := M.2.2 0 (by omega)
          rw [a] at h
          exact h.not_ge (mem_Ioc.mp u).2
        omega
      obtain ⟨t,k,j⟩ := ih (height n-c) (by omega) (by omega) L rfl
      have s : i≤t := le_of_not_gt fun o => (M.2.2 t o).not_ge j
      have Eq : c=b+G := by unfold c at *;omega
      omega
    refine ⟨i+D,by omega,?_⟩
    rw [shifted]
    exact (fall R (by omega) M.2.1).trans
      (Nat.pow_le_pow_right (by decide) (by unfold c;omega))

theorem resist {D G : ℕ} (e : 1≤D ∧ stop n≤D ∧ 100000*G=20754*D)
    (cost : ∀ {b z t : ℕ},clean n b z → D≤b → 2^(b-1)≤z → t≤D → 2^(b-G)<run z t) (u : z∈shell n) (w : z∉blocked n) (p : D≤b) (l : b≤height n)
    (h : run z t≤2^b) : 100000*(height n-b)≤20754*(t+D) := by
  generalize hv : height n-b=v
  induction v using Nat.strong_induction_on generalizing b t with
  | h v ih =>
    by_cases g : v≤G
    · omega
    let c := b+G
    have y : b<c := by unfold c;omega
    have L : c≤height n := by unfold c;omega
    obtain ⟨i,_,M,R,_⟩ := every u w L (by omega : stop n≤c)
    have d := ih (height n-c) (by omega) (by omega) L M.2.1 rfl
    have s : i≤t := le_of_not_gt fun o => (M.2.2 t o).not_ge
      (h.trans (Nat.pow_le_pow_right (by decide) y.le))
    have k : D<t-i := by
      by_contra! a
      have F := cost R (by omega) (mem_Icc.mp (entry u L (by omega) M)).1 a
      rw [←shifted,Nat.add_sub_of_le s,show c-G=b by unfold c;omega] at F
      exact F.not_ge h
    have h1 : v=height n-c+G := by clear * - hv L;unfold c at *;omega
    rw [h1]
    have x : i+D<t := by clear * - k s;omega
    linarith only [d,x,e.2.2]

theorem fast (u : z∈shell n) (w : z∉blocked n) (p : step n≤b) (l : b≤height n) :
    ∃ t,83*t≤400*(height n-b)+83*step n ∧ run z t≤2^b :=
  advance (n:=n) (z:=z) (b:=b) (D:=step n) (G:=gain n) ⟨(Nat.le_trans (by decide : 1≤5000000000) (sizes n).1),(sizes n).2.1,(sizes n).2.2.1⟩
    (fun h k e => StripRelayPace.drop h k e) u w p l

theorem slow (u : z∈shell n) (w : z∉blocked n) (p : step n≤b) (l : b≤height n)
    (h : run z t≤2^b) : 100000*(height n-b)≤20754*(t+step n) :=
  resist (n:=n) (z:=z) (b:=b) (t:=t) (D:=step n) (G:=loss n) ⟨(Nat.le_trans (by decide : 1≤5000000000) (sizes n).1),(sizes n).2.1,(sizes n).2.2.2⟩
    (fun g k e a => StripRelayPace.floor g k e a) u w p l h
#print axioms fast
#print axioms slow
end
end StripRelayTime
