-- Lean 4.30.0-rc2. True opposite colours on paired affine lifts of every low block.
import GuardSourceBloom
namespace GuardSourceColors
open GuardSourceBloom SourceBranch GateTest Clock24 CrossScale LockGoal Filter Classical
noncomputable section

theorem good {w d h x : ℕ} (a : x∈tree w d h) : StripClockCost.keep h x :=
  (Finset.mem_filter.mp (Finset.mem_filter.mp (sub w d h a)).1).2

theorem lift {w d h x r : ℕ} (a : x∈tree w (d+1) h) (p : r<2^w) :
    ∃ j t, h+w<j ∧ 0<t ∧ (x+2^(h+1)*(r+2^w*t))∈tree w d j ∧
      Witness j (x+2^(h+1)*r) (h+1+w) t ∧ Witness j x (h+1) (r+2^w*t) := by
  obtain ⟨j,l,y,b,e⟩ := (Finset.mem_filter.mp a).2 r p
  let t := y/2^(h+1+w)
  have z : x+2^(h+1)*r+2^(h+1+w)*t=y := by rw [← e];exact Nat.mod_add_div _ _
  have q : x+2^(h+1)*(r+2^w*t)=y := by rw [← z,pow_add];ring
  have v : 0<t := (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr (by
    rw [Nat.succ_mul,Nat.zero_mul,zero_add]; exact (Nat.pow_le_pow_right (by decide) (show h+1+w≤j by omega)).trans (good b).1.1.1)
  exact ⟨j,t,l,v,by rwa [q],witnessed (by rw [z];exact good b),witnessed (by rw [q];exact good b)⟩

def Pair (x m u : ℕ) :=
  Converges (run x m + 3^(odds x m)*u) ∧
  ¬ Converges (run (x+1) m + 3^(odds (x+1) m)*u)

theorem paired {w d h x : ℕ} (a : x∈tree w (d+1) h) :
    Pair x (h+1) 0 ∧ ∀ r<2^w, ∃ t, 0<t ∧ Pair x (h+1) (r+2^w*t) := by
  constructor
  · have c := (good a).1.1.2
    simp only [Pair,mul_zero,add_zero]
    exact ⟨(WordCover.reach _ _).mp c.1,fun e => c.2 ((WordCover.reach _ _).mpr e)⟩
  intro r l
  obtain ⟨_,t,_,v,_,_,b⟩ := lift a l
  refine ⟨t,v,?_⟩
  simpa only [Pair,arm,Nat.sub_self,pow_zero,one_mul] using (b.2 (h+1) le_rfl).2.2.2.2

theorem noMeet {x m u v : ℕ} (p : Pair x m u) (q : Pair x m v) (i j : ℕ) :
    run (run x m + 3^(odds x m)*u) i ≠ run (run (x+1) m + 3^(odds (x+1) m)*v) j := by
  intro e
  have c := (WordCover.reach _ i).mp p.1
  rw [e] at c
  exact q.2 ((WordCover.reach _ _).mpr c)

theorem sufficient {w : ℕ} (v : ∀ᶠ h in atTop, ∀ x∈core h,
    ∃ r<2^w, ∀ t, 0<t → ¬Pair x (h+1) (r+2^w*t)) : CollatzGoal.FinalBound := by
  apply CollatzGoal.criterion.mp
  intro x p
  by_contra b
  apply forced ⟨x,p,b⟩ w 1
  apply summable_zero.congr_atTop
  filter_upwards [v] with h s
  have z : tree w 1 h=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro y a
    obtain ⟨r,l,n⟩ := s y (sub w 1 h a)
    obtain ⟨t,u,g⟩ := (paired a).2 r l
    exact n t u g
  simp [GuardSourceTower.mass,z]
#print axioms lift
#print axioms paired
#print axioms noMeet
#print axioms sufficient
end
end GuardSourceColors
