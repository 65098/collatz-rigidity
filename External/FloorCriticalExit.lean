import FloorGrowthLoss
import FloorExitMass

/-! At an upper exit, reaching the threshold early suffices for a lower
bound at the final observation clock. The growth loss excludes low sources. -/
namespace FloorCriticalExit
open Finset EventualFloorFlow FloorExitFiber PeriodPropagation Q1Retention PeriodMoment
variable {N L t q b : ℕ} {E : Finset ℕ}

theorem last (a : ∀ y ∈ E, exit N y) (u : b ∈ F N t E) :
    N ≤ 2*S^[t] b := by
  obtain ⟨_,_,r,p,h⟩ := mem.mp u
  rcases p.eq_or_lt with e|e
  · subst r
    exact (location (a _ h)).2.1
  have z := after (a _ h) (show 0<t-r by omega)
  rw [←Function.iterate_add_apply,Nat.sub_add_cancel p] at z
  omega

theorem tail : ∃ C : ℝ, 0<C ∧ ∀ {N H t : ℕ} {E : Finset ℕ},
    64≤H → 1≤t → (∀ y ∈ E, exit N y) →
    (∀ b ∈ F N t E, 2^H ≤ b) →
    (∑ y∈E, v t y) ≤ C * ShellInput.cost H := by
  obtain ⟨D,d,r⟩ := FloorExitMass.bound
  have s := saved_pos
  refine ⟨(D:ℝ)*15/saved,by positivity,?_⟩
  intro N H t E l p a w
  apply (r p a).trans
  rw [div_mul_eq_mul_div,le_div_iff₀ s,mul_assoc,mul_comm _ saved,mul_assoc]
  exact mul_le_mul_of_nonneg_left (EventualMinimum.high l w) (by positivity)

theorem height (u : 2^q*L ≤ t+L)
    (g : (3/2:ℝ)^t*(2/3:ℝ)^q*2^L < (N:ℝ)/2)
    (a : ∀ y ∈ E, exit N y) (p : b ∈ F N t E) : 2^L ≤ b+1 := by
  by_contra! h
  have l : (2^q-1)*L ≤ t := by rw [Nat.sub_mul,one_mul];omega
  have z := FloorGrowthLoss.bound (mem.mp p).2.1.1 h l
  rw [←mul_assoc] at z
  have k : (b:ℝ)+1 < 2^L := by exact_mod_cast h
  have e := z.trans_lt ((mul_lt_mul_of_pos_left k (by positivity)).trans g)
  have d : (N:ℝ) ≤ 2*(S^[t] b:ℝ) := by exact_mod_cast last a p
  linarith only [d,e]

theorem bound : ∃ C : ℝ, 0<C ∧ ∀ {N L t q : ℕ} {E : Finset ℕ},
    65≤L → 1≤t → 2^q*L ≤ t+L →
    (3/2:ℝ)^t*(2/3:ℝ)^q*2^L < (N:ℝ)/2 →
    (∀ y ∈ E, exit N y) → (∑ y∈E, v t y) ≤ C * ShellInput.cost (L-1) := by
  obtain ⟨C,c,w⟩ := tail
  refine ⟨C,c,?_⟩
  intro N L t q E l p u g a
  apply w (by omega) p a
  intro b hb
  have d := height u g a hb
  have e : (2:ℕ)^L=2^(L-1)*2 := by rw [←pow_succ, Nat.sub_add_cancel (by omega : 1≤L)]
  omega

#print axioms height
#print axioms bound
end FloorCriticalExit
