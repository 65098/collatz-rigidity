import Q3FiniteTree

/-! Harmonic mass equals weighted final mass plus the losses along
the actual prefixes. Group each depth by its own distinct image. -/
namespace HarmonicUpper
open Finset Q1Retention PeriodSpine PeriodMoment
noncomputable section
variable {B : Finset ℕ}

def retained (B : Finset ℕ) (n : ℕ) := ∑ b ∈ B, weight b n / (b:ℝ)
def loss (B : Finset ℕ) (j : ℕ) :=
  ∑ z ∈ B.image (S^[j]), v j z / (3*(z:ℝ)+1)

theorem odd (o : ∀ b ∈ B, b%2=1) (j : ℕ) {z : ℕ} (hz : z ∈ B.image (S^[j])) :
    z%2=1 := by
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hz
  have p := o b hb
  exact oddIter (by omega) p j

theorem push (o : ∀ b ∈ B, b%2=1) (j : ℕ) (f : ℕ → ℝ) (a : ∀ z, 0 ≤ f z) :
    (∑ b ∈ B, weight b j / (b:ℝ) * f (S^[j] b)) ≤ ∑ z ∈ B.image (S^[j]), v j z * f z := by
  rw [←sum_fiberwise_of_maps_to (g:=S^[j]) (t:=B.image (S^[j]))
    (fun _ h => mem_image_of_mem _ h)]
  apply sum_le_sum
  intro z hz
  have e := Q3FiniteTree.tree z j (B.filter fun b => S^[j] b = z) (odd o j hz)
    (fun b hb => ⟨o b (mem_filter.mp hb).1,(mem_filter.mp hb).2⟩)
  apply le_trans _ (mul_le_mul_of_nonneg_right e (a z))
  rw [sum_mul]
  apply le_of_eq
  exact sum_congr rfl (fun b hb => by rw [(mem_filter.mp hb).2])

theorem final_mass (o : ∀ b ∈ B, b%2=1) (n : ℕ) :
    retained B n ≤ ∑ y ∈ B.image (S^[n]), v n y := by
  simpa [retained] using push o n (fun _ => 1) (fun _ => zero_le_one)

theorem step (o : ∀ b ∈ B, b%2=1) (j : ℕ) :
    retained B j - retained B (j+1) ≤ loss B j := by
  have h := push o j (fun z => 1/(3*(z:ℝ)+1)) (fun _ => by positivity)
  simp only [mul_one_div] at h
  apply le_trans _ h
  rw [retained,retained,←sum_sub_distrib]
  apply le_of_eq
  apply sum_congr rfl
  intro b _
  rw [show weight b (j+1) = weight b j * w (S^[j] b) from prod_range_succ _ _,w]
  ring

theorem bound (o : ∀ b ∈ B, b%2=1) (n : ℕ) :
    (∑ b ∈ B, (1:ℝ)/b) ≤ (∑ y ∈ B.image (S^[n]), v n y) +
      ∑ j ∈ range n, loss B j := by
  have a := sum_le_sum (s:=range n) (fun j _ => step o j)
  rw [sum_range_sub'] at a
  have e : retained B 0 = ∑ b ∈ B, (1:ℝ)/b := by simp [retained,weight]
  linarith only [a,e,final_mass o n]

#print axioms bound
end
end HarmonicUpper
