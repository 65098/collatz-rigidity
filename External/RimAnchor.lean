import RimUniform
namespace RimAnchor
open Finset Classical CrossScale NetGraph NetBad ScaleAtom RimAP Filter Topology
noncomputable section
variable {N x y a : ℕ} {A : Finset ℕ}

def basin (a x : ℕ) := ∃ i j, run x i = run a j
def weight (a : ℕ) := dens (basin a)

theorem self (a : ℕ) : basin a a := ⟨0,0,rfl⟩

theorem stable (a x : ℕ) : basin a (T x) ↔ basin a x := by
  constructor
  · rintro ⟨i,j,e⟩
    exact ⟨1+i,j,by rw [Clock24.shifted];exact e⟩
  rintro ⟨i,j,e⟩
  cases i with
  | zero =>
    change x=run a j at e
    exact ⟨0,j+1,by rw [run,run,←e]⟩
  | succ i =>
    rw [Nat.add_comm i 1,Clock24.shifted] at e
    exact ⟨i,j,e⟩

theorem subset (u : atom N A) (f : a ∈ A) : ∀ x ∈ A, basin a x :=
  ScaleAtom.full u f (self a) (fun x _ _ => stable a x)

theorem witness (u : E a) (l : a<N) : ∃ B, atom N B ∧ a ∈ B := by
  obtain ⟨B,v,w,_⟩ := existsAt (realSet N) (mem_filter.mpr ⟨mem_range.mpr l,u⟩)
  exact ⟨B,v,w⟩

theorem linked (x i : ℕ) :
    ∀ᶠ N in atTop, ∀ B, legal N B → (run x i ∈ B ↔ x ∈ B) := by
  induction i with
  | zero => exact Eventually.of_forall fun _ _ _ => Iff.rfl
  | succ i ih =>
    filter_upwards [ih,eventually_gt_atTop (run x i),eventually_gt_atTop (T (run x i))] with n v p q
    intro B h
    rw [run,h.2.2.2 _ p q,v B h]

theorem attach (a H : ℕ) :
    ∀ᶠ N in atTop, ∀ B, legal N B → a ∈ B → ∀ x < H, basin a x → x ∈ B := by
  have f : ∀ᶠ N in atTop, ∀ x ∈ range H, basin a x →
      ∀ B, legal N B → a ∈ B → x ∈ B := by
    rw [eventually_all_finset]
    intro z _
    by_cases h : basin a z
    · obtain ⟨i,j,e⟩ := h
      filter_upwards [linked z i,linked a j] with n l r
      intro _ B u p
      exact (l B u).mp (by rw [e];exact (r B u).mpr p)
    exact Eventually.of_forall fun _ t => False.elim (h t)
  filter_upwards [f] with N v
  exact fun B u p x l h => v x (mem_range.mpr l) h B u p

theorem badAnchors (H : ℕ) :
    ∀ᶠ N in atTop, ∀ B, legal N B → ∀ x ∈ B, x < H → E x := by
  have f : ∀ᶠ N in atTop, ∀ x ∈ range H, GateTest.Converges x → ∀ B, legal N B → x ∉ B := by
    rw [eventually_all_finset]
    intro x _
    by_cases h : GateTest.Converges x
    · obtain ⟨t,e⟩ := h
      exact (ScaleEntry.excludePoint e).mono fun _ v _ => v
    exact Eventually.of_forall fun _ t => False.elim (h t)
  filter_upwards [f] with N v
  intro B h x q a
  exact ⟨Nat.pos_of_ne_zero (by rintro rfl;exact h.2.1 q),
    fun b => v x (mem_range.mpr a) b B h q⟩

theorem contained (p : E a) (z : basin a x) : E x := by
  obtain ⟨i,j,e⟩ := z
  exact (NetShift.stable NetBad.stable x i).mp
    (by rw [e];exact (NetShift.stable NetBad.stable a j).mpr p)

theorem le (p : E a) : weight a ≤ ScaleBad.density :=
  div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (NetCompact.monotone (stable a) (fun _ => contained p)) (by norm_num)) ScaleLog.pos.le

theorem nonneg (a : ℕ) : 0 ≤ weight a :=
  div_nonneg (mul_nonneg (by norm_num) (NetCount.sign (stable a))) ScaleLog.pos.le
#print axioms attach
end
end RimAnchor
