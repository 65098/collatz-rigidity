-- Lean 4.30.0-rc2. One bit at a time on signed scaled source displacements.
import IslandPortRatioSavings
namespace IslandPortRatioHalve
open IslandPortRatioRelay IslandPortRatioChain IslandPortRatioLevels IslandPortRatioSavings
open GuardLinkFan Finset Classical ForestGateFamily StripGateClock
noncomputable section
variable {n : ℕ} {P : ℕ → Port n} {V : Finset ℕ} {K H h G : ℕ}

def D (P : ℕ → Port n) (i : ℕ → ℕ) (v : ℕ) : ℤ :=
  2^height n * dx (P v) (i v)
theorem metric {i : ℕ → ℕ} {v w : ℕ} :
    tight P i H v w ↔ |D P i v-D P i w|≤16*(2:ℤ)^H := by
  unfold tight Tight D
  rw [← mul_sub,abs_mul,abs_of_pos (show (0:ℤ)<2^height n by positivity)]

theorem half {i : ℕ → ℕ} (p : ∀ v∈V,∀ w∈V,tight P i (H+1) v w) :
    ∃ T⊆V, V.card≤2*T.card ∧ ∀ v∈T,∀ w∈T,tight P i H v w := by
  by_cases e : V.Nonempty
  · obtain ⟨x,s,m⟩ := exists_min_image V (D P i) e
    let b := D P i x+16*(2:ℤ)^H
    let A := V.filter fun v => D P i v≤b
    let B := V.filter fun v => ¬D P i v≤b
    have c : A.card+B.card=V.card := card_filter_add_card_filter_not _
    have r (v) (t : v∈V) : D P i v≤b+16*(2:ℤ)^H := by
      have q := (abs_le.mp (metric.mp (p v t x s))).2
      rw [pow_succ] at q
      unfold b;omega
    rcases le_total B.card A.card with j|j
    · refine ⟨A,filter_subset _ _,by omega,?_⟩
      intro v t w o
      obtain ⟨u,l⟩ := mem_filter.mp t
      obtain ⟨f,g⟩ := mem_filter.mp o
      have := m v u
      have := m w f
      unfold b at l g
      rw [metric,abs_le];omega
    refine ⟨B,filter_subset _ _,by omega,?_⟩
    intro v t w o
    obtain ⟨u,l⟩ := mem_filter.mp t
    obtain ⟨f,g⟩ := mem_filter.mp o
    have := r v u
    have := r w f
    rw [metric,abs_le];omega
  exact ⟨V,Subset.refl _,by omega,fun v t => (e ⟨v,t⟩).elim⟩

def Free (P : ℕ → Port n) (V : Finset ℕ) (H h : ℕ) :=
  ∀ v∈V,∀ w∈V,v≠w → ∃ j≤h, fits n H j ∧ Nonempty (Link (P v) (P w) j)

inductive Route (P : ℕ → Port n) (V : Finset ℕ) (K : ℕ) : ℕ → ℕ → Prop where
  | stop : Route P V K K 0
  | pay {H G : ℕ} : Route P V K H G → Route P V K (H+1) G
  | skip {H h G : ℕ} : h≤H → Free P V H h → Route P V K h G → Route P V K H (H-h+G)

theorem lower (p : Route P V K H G) : K≤H := by induction p <;> omega

theorem pack {i : ℕ → ℕ} (a : 2^128≤n) (p : Route P V K H G)
    (d : ∀ v∈V, Valid (P v) (i v))
    (e : ∀ v∈V,∀ w∈V,tight P i K v w → v=w) :
    ∀ T⊆V,(∀ v∈T,∀ w∈T,tight P i H v w) → T.card*2^G≤2^(H-K) := by
  induction p with
  | stop =>
    intro T t m
    simpa using (card_le_one.mpr (fun v u w s => e v (t u) w (t s) (m v u w s)) : T.card≤1)
  | @pay H G p ih =>
    intro T t m
    obtain ⟨U,b,c,q⟩ := half m
    have l : K≤H := lower p
    rw [show H+1-K=H-K+1 by omega,pow_succ]
    apply le_trans (Nat.mul_le_mul_right _ c)
    rw [mul_assoc,mul_comm 2]
    exact Nat.mul_le_mul_right _ (ih U (b.trans t) q)
  | @skip H h G l f p ih =>
    intro T t m
    have r : K≤h := lower p
    rw [pow_add,← mul_assoc,mul_comm T.card,mul_assoc]
    apply le_trans (Nat.mul_le_mul_left _ (ih T t ?_))
    · rw [← pow_add,show H-h+(h-K)=H-K by omega]
    intro v u w s
    by_cases b : v=w
    · subst w;rw [metric,sub_self,abs_zero];positivity
    obtain ⟨j,g,y,⟨L⟩⟩ := f v (t u) w (t s) b
    have o := (propagate a (d v (t u)) (d w (t s)) L (m v u w s) y).2
    exact le_trans o (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by decide : (1:ℤ)≤2) g) (by decide))
#print axioms pack
end
end IslandPortRatioHalve
