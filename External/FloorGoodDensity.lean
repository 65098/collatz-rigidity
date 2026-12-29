import FloorGoodForest
import FloorGoodLimit
import FloorRayTest

/-! A uniform inverse-height lower bound for the density of good
minimum labels distinguishes the two kinds of coalescence classes. -/
namespace FloorGoodDensity
open Finset Filter Topology FloorAtomTail FloorCanonical EventualMinimum CrossScale
noncomputable section
variable {x N b : ℕ} {c : ℝ}

def Lower (c : ℝ) : Prop := ∀ b : ℕ, good b → c ≤ b * mass b

def term (x b : ℕ) : ℝ := if least b = least x then b * mass b else 0
def shell (x N : ℕ) := ∑ b ∈ Ico N (2*N), term x b

theorem nonneg (x b : ℕ) : 0 ≤ term x b := by
  unfold term
  split
  · exact mul_nonneg (by positivity) (positive _)
  exact le_rfl

theorem witness (l : Lower c) (a : Function.Injective (run x)) (p : x < N) :
    ∃ b ∈ Ico N (2*N), good b ∧ least b = least x ∧ c ≤ term x b := by
  obtain ⟨b,e,u,d⟩ := FloorRayExit.witness (N:=2*N+1) a (by omega)
  obtain ⟨m,t,o,_⟩ := EventualFloorFlow.location e
  have r := e.1
  have f := permanent b
  rw [m] at f
  have g : good b := ⟨o,u,f⟩
  exact ⟨b,mem_Ico.mpr ⟨by omega,by omega⟩,g,d,by rw [term,if_pos d]; exact l b g⟩

theorem large (l : Lower c) (a : Function.Injective (run x)) (p : x < N) :
    c ≤ shell x N := by
  obtain ⟨b,t,_,_,q⟩ := witness l a p
  exact q.trans (single_le_sum (f:=term x) (fun b _ => nonneg _ _) t)

theorem stop (a : ¬Function.Injective (run x)) :
    ∀ᶠ b in atTop, term x b = 0 := by
  filter_upwards [EventualLateLimit.trapped a,eventually_gt_atTop 0] with b h p
  rw [term]
  split
  · rename_i e
    have u : mass b = 0 := by
      apply le_antisymm _ (positive b)
      by_contra! v
      exact h (FloorRayTest.late p e (floor v _))
    rw [u,mul_zero]
  exact rfl

theorem zero (a : ¬Function.Injective (run x)) :
    ∀ᶠ N in atTop, shell x N = 0 := by
  obtain ⟨M,r⟩ := eventually_atTop.mp (stop a)
  filter_upwards [eventually_ge_atTop M] with N t
  exact sum_eq_zero fun b hb => r b (t.trans (mem_Ico.mp hb).1)

theorem criterion (p : 0<c) (l : Lower c) (x : ℕ) :
    Function.Injective (run x) ↔ ∀ N > x, c ≤ shell x N := by
  refine ⟨fun a _ t => large l a t,?_⟩
  intro h
  by_contra a
  obtain ⟨N,t,z⟩ := ((eventually_gt_atTop x).and (zero a)).exists
  exact p.not_ge ((h N t).trans_eq z)

theorem limit (p : 0<c) (l : Lower c) (x : ℕ) :
    Tendsto (term x) atTop (𝓝 0) ↔ ¬Function.Injective (run x) := by
  constructor
  · intro t a
    obtain ⟨N,r⟩ := eventually_atTop.mp (t.eventually (gt_mem_nhds p))
    obtain ⟨b,v,_,_,u⟩ := witness l a (show x < N+x+1 by omega)
    exact u.not_gt (r b ((show N ≤ N+x+1 by omega).trans (mem_Ico.mp v).1))
  exact fun a => tendsto_const_nhds.congr' ((stop a).mono (fun _ t => t.symm))

theorem series (p : 0<c) (l : Lower c) (x : ℕ) :
    Summable (term x) ↔ ¬Function.Injective (run x) := by
  refine ⟨fun s => (limit p l x).mp s.tendsto_atTop_zero,?_⟩
  intro a
  obtain ⟨M,t⟩ := eventually_atTop.mp (stop a)
  exact summable_of_ne_finset_zero (s:=range M) (fun b hb => t b (le_of_not_gt (mt mem_range.mpr hb)))

theorem support (t : 0 < mass b) : good b := by
  by_contra h
  obtain ⟨n,r,s⟩ := (((point b).eventually (lt_mem_nhds (half_lt_self t))).and
    (FloorAtomTail.null.eventually (gt_mem_nhds (half_pos t)))).exists
  have v : @Finset.filter ℕ (fun x => minimum x=b) (fun x => Classical.propDecidable _) (Q3ShellCount.box n) ⊆ error n := by
    intro x hx
    obtain ⟨p,q⟩ := (@Finset.mem_filter ℕ (fun x => minimum x=b) (fun x => Classical.propDecidable _) _ _).mp hx
    by_contra a
    exact h (q ▸ (outside p a).2)
  have u : FloorLaw.freq (fun x => minimum x=b) n ≤ (error n).card/(2:ℝ)^n := by
    unfold FloorLaw.freq
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Nat.cast_le.mpr
    exact card_le_card v
  exact s.not_ge (r.le.trans u)

theorem lower : ∃ c : ℝ, 0<c ∧ ∀ b : ℕ, good b → c ≤ b * mass b := by
  obtain ⟨C,p,f⟩ := FloorGoodForest.forest
  refine ⟨1/(8*(C:ℝ)*88),by positivity,?_⟩
  intro b g
  have z : 0<b := by have := g.1; omega
  have u : 1/(8*(C:ℝ)*b) ≤ 88 * mass b := by
    apply FloorGoodLimit.bound
    filter_upwards [f b g] with n h
    obtain ⟨A,a,e⟩ := h
    refine ⟨A,?_,?_⟩
    · intro x hx
      obtain ⟨o,w,r⟩ := a x hx
      exact ⟨by omega,w,r⟩
    rw [←mul_div_assoc,mul_one]
    exact e
  rw [div_le_iff₀ (by positivity)] at u ⊢
  linarith only [u]

theorem classify (b : ℕ) : 0 < mass b ↔ good b := by
  obtain ⟨c,p,l⟩ := lower
  exact ⟨support,fun g => pos_of_mul_pos_right (p.trans_le (l b g)) (Nat.cast_nonneg b)⟩

theorem uniform : ∃ c : ℝ, 0<c ∧ Lower c ∧ ∀ x : ℕ,
    (Function.Injective (run x) ↔ ∀ N > x, c ≤ shell x N) := by
  obtain ⟨c,p,l⟩ := lower
  exact ⟨c,p,l,criterion p l⟩

theorem summable (x : ℕ) : Summable (term x) ↔ ¬Function.Injective (run x) := by
  obtain ⟨c,p,l⟩ := lower
  exact series p l x

#print axioms lower
#print axioms classify
#print axioms uniform
#print axioms summable
end
end FloorGoodDensity
