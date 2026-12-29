import MinDrift
namespace MinStats
open Finset Classical CrossScale Clock24 Filter Topology TimedClock TimedFloor MinArrival MinRadius MinDrift
noncomputable section

def typical (x : ℕ) := ∃ j, first x j ∧ close x j

theorem tracePath {M x : ℕ} (w : LoadFiber.Window M (H (bits M)))
    (a : x ∈ Ico M (2*M)) (u : x ∉ exceptions M)
    (p : (LoadPath.drift (bits M):ℝ)+nominal (bits M)+d (bits M)+1 ≤ 20001*rad (bits M)) :
    typical x := by
  obtain ⟨e,z,v,i,f,s⟩ := obtainGood (LoadFiber.ceiling w) a u
  have b : x ∈ LoadFiber.band M (H (bits M)) z i := mem_filter.mpr ⟨a,e,f⟩
  obtain ⟨r,h,g⟩ := estimates w v b
  obtain ⟨j,y,l,t⟩ := firstAfter f s
  have m := MinRadius.mono w.pos (mem_Ico.mp a).1
  refine ⟨j,y,MinDrift.extend (R:=(nominal (bits M):ℝ)) r h g l ?_ ?_⟩
  · exact_mod_cast t
  linarith only [m,p]

theorem restrict {M c : ℕ} {S : Finset ℕ} (q : c*S.card < M)
    (h : ∀ x ∈ Ico M (2*M), x ∉ S → typical x) :
    c*(TimedPrefix.row (fun x => ¬typical x) M).card < M := by
  refine lt_of_le_of_lt (Nat.mul_le_mul_left _ (card_le_card ?_)) q
  intro x u
  have get {P : ℕ → Prop} (w : x ∈ TimedPrefix.row P M) : x ∈ Ico M (2*M) ∧ P x := mem_filter.mp w
  obtain ⟨a,e⟩ := get u
  exact Classical.byContradiction fun y => e (h x a y)

theorem clocks : TimedPrefix.sparse (fun x => ¬typical x) := by
  apply TimedPrefix.lift
  intro c
  filter_upwards [negligible c,eventually_gt_atTop 0,
    RapidLimit.large.eventually (eventually_ge_atTop (2^60)),RapidLimit.large.eventually control]
    with M g p l h
  have w : LoadFiber.Window M (H (bits M)) :=
    ⟨p,l,(height (bits M)).1,(height (bits M)).2⟩
  exact restrict (M:=M) (c:=c) (S:=exceptions M) g (fun x a y => tracePath w a y h)

theorem unique {x i j : ℕ} (a : first x i) (b : first x j) : i=j := by
  rcases lt_trichotomy i j with l|l|l
  · exact ((a.1 j).not_gt (b.2 i l)).elim
  · exact l
  exact ((b.1 i).not_gt (a.2 j l)).elim

theorem converges {x j : ℕ} (p : 0<x) (a : first x j) :
    GateTest.Converges x ↔ run x j=1 := by
  refine ⟨?_,fun h => ⟨j,h⟩⟩
  rintro ⟨t,w⟩
  have := a.1 t
  have := GateTest.pos x j p
  omega
#print axioms clocks
end
end MinStats
