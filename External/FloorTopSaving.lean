import FloorTopHalf

/-! A fixed fractional saving along arbitrarily late shells. The only
external input is the two-block first and second moment law. -/
namespace FloorTopHalf
open FloorTopLaw FloorForce FloorClock GateTest Filter Topology
noncomputable section
variable {p η : ℝ}

def share (h : ℕ) := (misses h (limit h)).card / (2:ℝ)^h

def saving (η : ℝ) : Prop :=
  ∀ ε : ℝ, 0<ε → ∀ K : ℕ, ∃ h ≥ K,
    rate h ≤ 2*(1-η)*share h*(1-share h)+ε

def Test : Prop := ∃ η : ℝ, 0<η ∧ η<1 ∧ saving η

theorem shareLimit (q : Law bad 1 p) : Tendsto share atTop (𝓝 p) := by
  have g := FloorGap.ratio limit (Eventually.of_forall fun _ => le_rfl)
  simpa only [share,sub_add_cancel,zero_add] using g.add (meanLimit subset q)

theorem varianceLimit (q : Law bad 1 p) :
    Tendsto (fun h => share h*(1-share h)) atTop (𝓝 (p*(1-p))) :=
  (shareLimit q).mul ((shareLimit q).const_sub 1)

theorem savingLimit (q : Law bad 1 p) (η : ℝ) :
    Tendsto (fun h => rate h - 2*(1-η)*share h*(1-share h)) atTop
      (𝓝 (2*η*p*(1-p))) := by
  have y := (rateLimit q).sub ((varianceLimit q).const_mul (2*(1-η)))
  rw [show 2*p*(1-p)-2*(1-η)*(p*(1-p)) = 2*η*p*(1-p) by ring] at y
  simpa only [mul_assoc] using y

theorem fixed (q : Law bad 1 p) (e : 0<η) :
    saving η ↔ ∀ x, 0<x → Converges x := by
  constructor
  · intro w x a
    by_contra f
    obtain ⟨u,v⟩ := interior q ⟨x,a,f⟩
    have b := sub_pos.mpr v
    have z : 0 < 2*η*p*(1-p) := by positivity
    obtain ⟨K,g⟩ := eventually_atTop.mp
      ((savingLimit q η).eventually (lt_mem_nhds (half_lt_self z)))
    obtain ⟨h,t,l⟩ := w _ (half_pos z) K
    exact (g h t).not_ge (by linarith only [l])
  intro w ε a K
  have f := savingLimit q η
  rw [absent q w,mul_zero,zero_mul] at f
  obtain ⟨h,t,l⟩ := ((eventually_ge_atTop K).and (f.eventually (gt_mem_nhds a))).exists
  exact ⟨h,t,by linarith only [l]⟩

theorem savingCriterion (q : Law bad 1 p) : Test ↔ ∀ x, 0<x → Converges x := by
  constructor
  · rintro ⟨η,e,_,w⟩
    exact (fixed q e).mp w
  intro w
  exact ⟨1/2,by norm_num,by norm_num,(fixed q (by norm_num : (0:ℝ)<1/2)).mpr w⟩

#print axioms shareLimit
#print axioms varianceLimit
#print axioms savingLimit
#print axioms fixed
#print axioms savingCriterion
end
end FloorTopHalf
