import FuseMaximum
namespace FuseLimit
open FuseState Filter Topology
noncomputable section

def miss : ℕ → State → ℝ
  | 0, w => if w=(0,0) then 0 else 1
  | t+1,w => (miss t (lo w)+miss t (hi w))/2

theorem zero (t : ℕ) : miss t (0,0)=0 := by
  induction t with
  | zero => simp [miss]
  | succ t ih =>
    change (miss t (0,0)+miss t (0,0))/2=0
    rw [ih];norm_num

theorem pos (t : ℕ) (w : State) : 0 ≤ miss t w := by
  induction t generalizing w with
  | zero => unfold miss; split <;> norm_num
  | succ t ih => rw [miss]; exact div_nonneg (add_nonneg (ih _) (ih _)) (by norm_num)

theorem cap (t : ℕ) (w : State) : miss t w ≤ 1 := by
  induction t generalizing w with
  | zero => unfold miss; split <;> norm_num
  | succ t ih => rw [miss];linarith only [ih (lo w),ih (hi w)]

theorem decreasing (w : State) : Antitone (fun t => miss t w) := by
  apply antitone_nat_of_succ_le
  intro t
  induction t generalizing w with
  | zero =>
    by_cases e : w=(0,0)
    · rw [e,zero,zero]
    exact (cap 1 w).trans (by rw [miss,if_neg e])
  | succ t ih =>
    change (miss (t+1) (lo w)+miss (t+1) (hi w))/2 ≤ (miss t (lo w)+miss t (hi w))/2
    exact div_le_div_of_nonneg_right (add_le_add (ih _) (ih _)) (by norm_num)

theorem limit (w : State) : Tendsto (fun t => miss t w) atTop (𝓝 0) := by
  let f := fun w => ⨅ t : ℕ, miss t w
  have b (v : State) : BddBelow (Set.range (fun t => miss t v)) :=
    ⟨0,by rintro _ ⟨t,rfl⟩;exact pos _ _⟩
  have g (v : State) : Tendsto (fun t => miss t v) atTop (𝓝 (f v)) :=
    tendsto_atTop_ciInf (decreasing v) (b v)
  have z : f (0,0) = 0 := by simp [f,zero]
  have p (v) : f v ≤ 1 := (ciInf_le (b v) 0).trans (cap _ _)
  have a (v) : 2*f v ≤ f (lo v)+f (hi v) := by
    have q : Tendsto (fun t => miss (t+1) v) atTop (𝓝 (f v)) :=
      (g v).comp (tendsto_add_atTop_nat 1)
    have r : Tendsto (fun t => miss (t+1) v) atTop (𝓝 ((f (lo v)+f (hi v))/2)) :=
      ((g (lo v)).add (g (hi v))).div_const _
    linarith only [tendsto_nhds_unique q r]
  have l := FuseMaximum.vanish f z p a w
  have y : 0 ≤ f w := le_ciInf (fun t => pos t w)
  exact (le_antisymm l y) ▸ g w
#print axioms limit
end
end FuseLimit
