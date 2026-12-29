import RimMatch
namespace RimClass
open Finset Classical CrossScale NetBad RimAP RimAnchor RimLaw RimMatch RimRate ScaleAtom Filter Topology
noncomputable section
variable {a x : ℕ} {ε : ℝ}

def label (a : ℕ) := if E a then weight a else 0
def largest := ⨆ a, label a

theorem above (a : ℕ) : label a ≤ ScaleBad.density := by
  unfold label
  split
  · exact RimAnchor.le (by assumption)
  exact div_nonneg (mul_nonneg (by norm_num) (NetCount.sign NetBad.stable)) ScaleLog.pos.le

theorem bounded (a : ℕ) : label a ≤ largest :=
  le_ciSup ⟨ScaleBad.density,by rintro _ ⟨x,rfl⟩;exact above x⟩ a

theorem range : 0 ≤ largest ∧ largest ≤ ScaleBad.density := by
  refine ⟨?_,ciSup_le above⟩
  apply le_trans _ (bounded 0)
  simp [label,E]

theorem same (h : basin a x) : basin a = basin x := by
  obtain ⟨i,j,l⟩ := h
  have f (b y z k n : ℕ) (v : run y k = run z n) : basin b y ↔ basin b z := by
    rw [←NetShift.stable (RimAnchor.stable b) y k,v,NetShift.stable (RimAnchor.stable b)]
  have r := (f x x a i j l).mp (RimAnchor.self x)
  have g (u v : ℕ) (q : basin u v) (y) (p : basin v y) : basin u y := by
    obtain ⟨k,n,s⟩ := p
    exact (f u y v k n s).mpr q
  funext y
  exact propext ⟨g _ _ r y,g _ _ ⟨i,j,l⟩ y⟩

theorem attained (e : ∃ x, E x) : ∃ a, E a ∧ weight a = largest := by
  by_cases h : ∃ x, E x ∧ 0 < weight x
  · obtain ⟨x,b,l⟩ := h
    have t := (StreamCost.decay.const_mul 2).div_const ScaleLog.D
    rw [mul_zero,zero_div] at t
    obtain ⟨k,p,q⟩ := ((eventually_ge_atTop 1).and (t.eventually_lt_const l)).exists
    let S := insert x ((Finset.range (NetFinite.threshold k)).filter E)
    obtain ⟨a,u,v⟩ := exists_max_image S weight (insert_nonempty ..)
    have r : E a := by
      rcases mem_insert.mp u with rfl|z
      · exact b
      exact (mem_filter.mp z).2
    refine ⟨a,r,le_antisymm (by simpa only [label,if_pos r] using bounded a) (ciSup_le ?_)⟩
    intro y
    unfold label
    split
    next j =>
      by_cases g : ∃ z, basin y z ∧ z < NetFinite.threshold k
      · obtain ⟨z,d,w⟩ := g
        have i : z ∈ S := mem_insert_of_mem (mem_filter.mpr ⟨mem_range.mpr w,contained j d⟩)
        rw [weight,same d]
        exact v z i
      have w := NetSum.small (P:=basin y) p (fun z s => le_of_not_gt (fun o => g ⟨z,s,o⟩))
      exact le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left w
        (by norm_num : (0:ℝ)≤2)) ScaleLog.pos.le) (q.le.trans (v x (mem_insert_self ..)))
    exact RimAnchor.nonneg _
  obtain ⟨x,p⟩ := e
  refine ⟨x,p,le_antisymm (by simpa only [label,if_pos p] using bounded x) (ciSup_le ?_)⟩
  intro y
  unfold label
  split
  · exact (le_of_not_gt (fun v => h ⟨y,by assumption,v⟩)).trans (RimAnchor.nonneg _)
  exact RimAnchor.nonneg _

theorem constant : 0 ≤ κ := ge_of_tendsto RimLaw.limit
  (Eventually.of_forall RimLaw.nonneg)

theorem pinned (a : ℕ) (v : 0<ε) :
    ∀ᶠ N : ℕ in atTop, ∀ B, atom N B → a ∈ B → |share N B-weight a*κ| < ε := by
  have y := (RimLaw.limit.comp (ScaleStable.grow (by decide : 0<2020))).const_mul (weight a)
  have o := show 0 < ε/3 by positivity
  obtain ⟨m,g,f⟩ := ((RimMatch.compare a o).and (Metric.tendsto_nhds.mp y _ o)).exists
  have r := RimLaw.law (RimAnchor.stable a) (clock m)
  filter_upwards [g,Metric.tendsto_nhds.mp r _ o] with N i j
  intro B u l
  rw [Real.dist_eq,abs_lt] at f j
  have b := abs_lt.mp (i B u l)
  rw [abs_lt]
  unfold weight
  simp only [Function.comp_def] at f
  unfold weight at f
  unfold clock at b j
  constructor <;> linarith only [b.1,b.2,j.1,j.2,f.1,f.2]
#print axioms pinned
end
end RimClass
