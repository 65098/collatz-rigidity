-- Lean 4.30.0-rc2. Each restart is at a real first landing of the same original orbit.
import IslandPortRatioRelayDrop
namespace IslandPortRatioRelayChain
open ForestGateFamily IslandPortRatioRelayMask IslandPortRatioRelayDrop
open Clock24 CrossScale GateTest FloorVisits Finset StripNearTest Classical
noncomputable section
variable {n z b t : ℕ}
theorem entry (u : z∈shell n) (l : b≤height n) (p : 0<b)
    (L : Landing (2^b) z (run z t) t) : run z t∈Icc (2^(b-1)) (2^b) := by
  refine mem_Icc.mpr ⟨?_,L.2.1⟩
  cases t with
  | zero => exact (Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_right l 1)).trans (mem_Ioc.mp u).1.le
  | succ t =>
    have y := L.2.2 t (Nat.lt_succ_self _)
    rw [←Nat.sub_add_cancel p,pow_succ 2 (b-1)] at y
    rw [run];unfold T;split <;> omega
theorem normal (u : z∈shell n) (w : z∉blocked n) (l : b≤height n) (p : 0<b)
    (L : Landing (2^b) z (run z t) t) (m : t≤5*height n) : clean n b (run z t) := by
  by_contra e
  apply w
  have c : z<2^(height n+1) := (mem_Ioc.mp u).2.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))
  refine mem_inter.mpr ⟨u,mem_biUnion.mpr ⟨b,mem_range.mpr (Nat.lt_succ_of_le l),?_⟩⟩
  exact mem_biUnion.mpr ⟨(run z t,t,odds z t),mem_product.mpr ⟨test (entry u l p L) e,
    mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le m),
    mem_range.mpr (Nat.lt_succ_of_le ((ForestGateFiber.oddCount ..).trans m))⟩⟩,
    mem_filter.mpr ⟨mem_range.mpr c,c.le,L,rfl⟩⟩
theorem chain (u : z∈shell n) (w : z∉blocked n) (l : b≤height n)
    (ex : ∃ t,t+5*b≤5*height n ∧ run z t≤2^b) :
    ∃ t,t≤5*height n ∧ run z t≤2^stop n := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    obtain ⟨t,m,e⟩ := ex
    by_cases g : b≤stop n
    · exact ⟨t,by omega,e.trans (Nat.pow_le_pow_right (by decide) g)⟩
    obtain ⟨j,r,k⟩ := FloorUnion.least (P:=fun i => run z i≤2^b) ⟨t,e⟩
    have y := k t e
    have L : Landing (2^b) z (run z j) j :=
      ⟨rfl,r,fun i f => lt_of_not_ge fun d => f.not_ge (k i d)⟩
    have d := drop (normal u w l (by omega) L (by omega)) (by omega) r
    exact ih (4*b/5) (by omega) (by omega) ⟨j+b,by omega,by rw [shifted];exact d⟩
theorem reach (u : z∈shell n) (w : z∉blocked n) :
    ∃ t,t≤5*height n ∧ run z t≤2^stop n :=
  chain u w le_rfl ⟨0,by omega,(mem_Ioc.mp u).2⟩
theorem every (u : z∈shell n) (w : z∉blocked n) (l : b≤height n) (p : stop n≤b) :
    ∃ t,t≤5*height n ∧ Landing (2^b) z (run z t) t ∧ clean n b (run z t) ∧
      run z (t+b)≤2^(4*b/5) := by
  obtain ⟨i,h,e⟩ := reach u w
  have d := e.trans (Nat.pow_le_pow_right (by decide : 0<2) p)
  obtain ⟨j,r,k⟩ := FloorUnion.least (P:=fun i => run z i≤2^b) ⟨i,d⟩
  have y := (k i d).trans h
  have L : Landing (2^b) z (run z j) j :=
    ⟨rfl,r,fun i f => lt_of_not_ge fun v => f.not_ge (k i v)⟩
  have c := normal u w l (by unfold stop at p;omega) L y
  exact ⟨j,y,L,c,by rw [shifted];exact drop c p r⟩
#print axioms every
end
end IslandPortRatioRelayChain
