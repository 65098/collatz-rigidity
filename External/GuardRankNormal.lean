-- Lean 4.30.0-rc2. A deterministic missing cylinder on the full retained pool.
import GuardRankNoise
namespace GuardRankNormal
open GuardRankReal GuardRankNoise ActiveWalk SummitTree StripNoise StripClockCost
open ChargeLanding CrossScale Clock24 GuardSourceBloom Classical

def width (h : ℕ) := limit (size (radius h+1) (h+1))
theorem pair {h x : ℕ} (a : 2^128≤h) (v : keep h x) :
    ∃ s, MatchState (arm x (h+1)) (arm (x+1) (h+1)) s ∧
      GuardRankReal.small (size (radius h+1) (h+1)) s := by
  have p := safe a (x:=x) (fun e => v.2 (.inl e))
  have q := safe a (x:=x+1) (fun e => v.2 (.inr e))
  rcases le_total (odds x (h+1)) (odds (x+1) (h+1)) with l|l
  · obtain ⟨s,u,t⟩ := matched p q (Nat.add_sub_of_le l).symm (by omega) (by omega)
    exact ⟨s,.inl u,t⟩
  obtain ⟨s,u,t⟩ := matched q p (Nat.add_sub_of_le l).symm (by omega) (by omega)
  exact ⟨s,.inr u,t⟩

theorem meet {n x r t : ℕ} (g : ¬SummitTree.miss (arm x n) (arm (x+1) n) t r) :
    run (x+2^n*r) (n+t)=run (x+2^n*r+1) (n+t) ∧
    odds (x+2^n*r) (n+t)=odds (x+2^n*r+1) (n+t) := by
  obtain ⟨p,q⟩ := DeepFork.shadow x r n
  have v := DeepFork.shadow (x+1) r n
  rw [add_right_comm x 1] at v
  rw [shifted,shifted (x+2^n*r+1),splitOdds,
    splitOdds (x+2^n*r+1),p,q,v.1,v.2]
  exact not_not.mp g

theorem gap {h x : ℕ} (a : 2^128≤h) (v : keep h x) :
    ∃ r<2^width h, ¬Ext DepthPool.pool (width h) r h x := by
  obtain ⟨s,p,q⟩ := pair a v
  obtain ⟨r,l,g⟩ := realise p (close q)
  refine ⟨r,l,?_⟩
  rintro ⟨j,_,y,b,e⟩
  have m := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp b).1).1).2.1.1.2
  have z := SummitResidue.project (StripIntercept.never (fun u => m.2 (u.mp m.1))
    (h+1+width h) (h+1+width h))
  rw [e] at z
  exact z (meet g)
#print axioms pair
#print axioms gap
end GuardRankNormal
