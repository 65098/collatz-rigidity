-- Lean 4.30.0-rc2. Every low word admits a linear-width full cylinder of equal-time coalescence.
import GuardRankReal
import GuardBloomWindow
import BandBranch
namespace GuardRankGap
open Classical GuardRankReal ActiveWalk SummitTree Clock24 CrossScale GuardSourceBloom
theorem merge {m x : ℕ} (u : x<2^m) :
    ∃ r<2^(77*m+4), ∀ y : ℕ, y%2^(78*m+4)=x+2^m*r →
      run y (78*m+4)=run (y+1) (78*m+4) ∧
      odds y (78*m+4)=odds (y+1) (78*m+4) := by
  have p : MatchState ⟨0,0⟩ ⟨1,0⟩ (0,1) := .inl (by simp [Rep])
  obtain ⟨r,b,g⟩ := front u p (by unfold GuardRankReal.small;decide : small 0 (0,1))
  simp only [limit,zero_add,SummitTree.miss,val,pow_zero,one_mul,not_not,
    show 77*m+4+m=78*m+4 by omega] at g
  rw [add_comm 1] at g
  refine ⟨r,by simpa [limit] using b,?_⟩
  intro y e
  let t := 78*m+4
  have a := DeepFork.shadow (y%2^t) (y/2^t) t
  have f := DeepFork.shadow (y%2^t+1) (y/2^t) t
  rw [Nat.mod_add_div] at a
  rw [add_right_comm _ 1,Nat.mod_add_div] at f
  change y%2^t=_ at e
  rw [e] at a f
  exact ⟨a.2.trans (by rw [g.1,g.2];exact f.2.symm),a.1.trans (g.2.trans f.1.symm)⟩

theorem empty {m x : ℕ} (u : x<2^m) :
    ∃ r<2^(77*m+4), ∀ y : ℕ, y%2^(m+(77*m+4))=x+2^m*r →
      ¬OrbitWindows.Boundary y := by
  obtain ⟨r,l,p⟩ := merge u
  refine ⟨r,l,?_⟩
  rw [show m+(77*m+4)=78*m+4 by omega]
  intro y e g
  exact StripIntercept.never (fun v => g.2 (v.mp g.1)) _ _ (p y e).1

theorem gap {h x : ℕ} (u : x<2^(h+1)) :
    ∃ r<2^(77*(h+1)+4), ¬Ext DepthPool.pool (77*(h+1)+4) r h x := by
  obtain ⟨r,l,p⟩ := empty u
  refine ⟨r,l,?_⟩
  rintro ⟨j,_,y,a,e⟩
  have v := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp a).1).1).2
  exact p y e v.1.1.2

theorem ceiling {h x w d : ℕ} (a : x∈GuardSourceGrid.rows DepthPool.pool w (d+1) h) :
    w<77*(h+1)+4 := by
  by_contra! l
  have fit := GuardBloomCost.fitsPool
  have v := GuardBloomWindow.wide fit (fun _ => Finset.Subset.refl _) l h a
  obtain ⟨r,p,g⟩ := gap (Finset.mem_range.mp (fit h (GuardSourceGrid.sub _ _ _ _ a)))
  obtain ⟨j,t,y,m,e⟩ := (Finset.mem_filter.mp v).2 r p
  exact g ⟨j,t,y,GuardSourceGrid.sub _ _ _ _ m,e⟩
#print axioms merge
#print axioms gap
#print axioms ceiling
end GuardRankGap
