import ScalePeak
namespace ScaleEntry
open Finset Classical CrossScale NetGraph ScaleAtom Filter Topology GateTest FloorVisits
open RapidWeights StreamLanding
noncomputable section
variable {A Z : Finset ℕ} {N H x t z : ℕ}

theorem excludePoint (a : run x t=1) :
    ∀ᶠ N in atTop, ∀ B, legal N B → x ∉ B := by
  induction t generalizing x with
  | zero =>
    change x=1 at a
    subst x
    exact Eventually.of_forall fun _ _ u => u.2.2.1
  | succ t ih =>
    rw [Nat.add_comm t 1,Clock24.shifted] at a
    filter_upwards [ih (x:=T x) a,eventually_gt_atTop x,eventually_gt_atTop (T x)] with n f p q
    exact fun B u w => f B u ((u.2.2.2 x p q).mpr w)

theorem outside (g : ∀ x, 0<x → Converges x) (H : ℕ) :
    ∀ᶠ N in atTop, ∀ B, legal N B → ∀ x ∈ B, H<x := by
  have f : ∀ᶠ N in atTop, ∀ x ∈ Icc 1 H, ∀ B, legal N B → x ∉ B := by
    rw [eventually_all_finset]
    intro y a
    obtain ⟨i,v⟩ := g y (mem_Icc.mp a).1
    exact excludePoint v
  filter_upwards [f] with N u
  intro B b y a
  have l : y ≠ 0 := by rintro rfl;exact b.2.1 a
  exact lt_of_not_ge fun w => u y (mem_Icc.mpr ⟨by omega,w⟩) B b a

theorem back (p : H<x) (a : through H Z (T x)) : through H Z x := by
  refine ⟨p,?_⟩
  intro z t u
  cases t with
  | zero => exact False.elim (p.not_ge ((show x=z from u.1).le.trans u.2.1))
  | succ t =>
    refine a.2 z t ⟨?_,u.2.1,?_⟩
    · have e := u.1
      rw [Nat.add_comm t 1,Clock24.shifted] at e
      exact e
    intro j l
    have v := u.2.2 (1+j) (by omega)
    rw [Clock24.shifted] at v
    exact v

theorem target (p : H<x) (a : Landing H x z t) : z ∈ targets H := by
  refine mem_Icc.mpr ⟨?_,a.2.1⟩
  obtain ⟨rfl,_,w⟩ := a
  cases t with
  | zero => simp [run];omega
  | succ t =>
    have := w t (Nat.lt_succ_self _)
    rw [run];unfold T;split <;> omega

theorem unique (u : atom N A) (l : ∀ y ∈ A, H<y) :
    ∃ Z ⊆ targets H, Z.card ≤ 1 ∧ ∀ y ∈ A, through H Z y := by
  obtain ⟨x,b⟩ := u.2.1
  have e : ∃ Z ⊆ targets H, Z.card ≤ 1 ∧ through H Z x := by
    by_cases q : ∃ z t, Landing H x z t
    · obtain ⟨z,t,a⟩ := q
      exact ⟨{z},singleton_subset_iff.mpr (target (l x b) a),by simp,
        StreamLanding.member (l x b) a (mem_singleton_self _)⟩
    exact ⟨∅,empty_subset _,by simp,⟨l x b,fun z t a => False.elim (q ⟨z,t,a⟩)⟩⟩
  obtain ⟨Z,s,c,r⟩ := e
  refine ⟨Z,s,c,ScaleAtom.full u b r ?_⟩
  intro y v w
  refine ⟨back (l y v),fun a => ?_⟩
  exact (StreamLanding.next _ a).resolve_right fun j => (l _ w).not_ge (mem_Icc.mp (s j)).2
#print axioms unique
end
end ScaleEntry
