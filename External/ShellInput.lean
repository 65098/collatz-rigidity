import ShellTotal
import NearShare

/-! One exceptional set of entrance indices works simultaneously for every
choice of depths and every finite family of initial values. -/
namespace ShellInput
open Finset Q1Retention CrossScale RecordShare ShellSharp
noncomputable section
variable {x L : ℕ} {B : Finset ℕ} {i j : ℕ → ℕ}

def place (x z : ℕ) : ℕ := Classical.epsilon (fun i => ∃ d, enters x z i d)

def small (x L : ℕ) : Finset ℕ := by
  classical
  exact (range (2^L)).filter (ShellSlope.candidate L x)

def bad (x L : ℕ) : Finset ℕ := (small x L).image (place x)

def count (L : ℕ) : ℝ := 44*((L:ℝ)+1)^3*rate^L
def cost (L : ℕ) : ℝ :=
  4*NearMix.C*(L:ℝ)^3 * (55*((L:ℝ)+1)^3*(rate/2)^L*ShellSum.D)

theorem card (l : 0<L) (p : 0<x) (g : Function.Injective (run x)) :
    ((bad x L).card:ℝ) ≤ count L := by
  classical
  apply le_trans (Nat.cast_le.mpr (card_image_le (f:=place x) (s:=small x L)))
  apply ShellTotal.small l p g
  · exact fun z hz => (mem_filter.mp hz).2
  exact fun z hz => mem_range.mp (mem_filter.mp hz).1

theorem skip {b t n : ℕ} (g : Function.Injective (run x))
    (o : b%2=1) (a : enters x b t n) (m : t ∉ bad x L) :
    2^L ≤ NearShare.z L b n := by
  classical
  by_contra! e
  have w : NearShare.z L b n ∈ small x L := by
    unfold small
    exact mem_filter.mpr ⟨mem_range.mpr e,NearShare.candidate L o a⟩
  have y := NearShare.cut L a
  have d : ∃ s, enters x (NearShare.z L b n) (place x (NearShare.z L b n)) s :=
    Classical.epsilon_spec (show ∃ i d, enters x (NearShare.z L b n) i d from ⟨t,_,y⟩)
  exact m (mem_image.mpr ⟨_,w,(unique g d.choose_spec y).1⟩)

theorem tail (l : 64 ≤ L) (p : 0<x) (g : Function.Injective (run x))
    (a : ∀ b ∈ B, b%2=1 ∧ enters x b (i b) (j (i b)))
    (m : ∀ b ∈ B, i b ∉ bad x L) :
    (∑ b ∈ B, weight b (j (i b)) / b) ≤ cost L := by
  apply (NearShare.share (by omega : 0<L) g a).trans
  have c := NearMix.base_pos.trans_le NearMix.le_C
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply ShellTotal.large l p g
  · intro z hz
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hz
    exact NearShare.candidate L (a b hb).1 (a b hb).2
  intro z hz
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hz
  exact skip g (a b hb).1 (a b hb).2 (m b hb)

#print axioms card
#print axioms tail
end
end ShellInput
