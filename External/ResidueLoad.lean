import FluxRemainder

namespace ResidueLoad
open Finset Classical Clock24 CrossScale SyracuseBalance SyracusePair SyracuseOccupation
noncomputable section

abbrev Family := ℕ → Finset ℕ
def Bounded (A : Family) := ∀ b, A b ⊆ Ico 1 (1+2^b)

def fiber (A : Family) (b s : ℕ) (r : Z s) :=
  (A b).filter fun z => odds z b = s ∧ (run z b : Z s) = r

def load (A : Family) (B : Finset ℕ) (s : ℕ) (r : Z s) : ℝ :=
  ∑ b ∈ B, ((fiber A b s r).card:ℝ)/2^b

variable {A : Family} {B : Finset ℕ} {b s : ℕ} {r : Z s}

theorem charge (p : Bounded A) :
    ((fiber A b s r).card:ℝ) / 2^b ≤ law b s r := by
  unfold law
  apply div_le_div_of_nonneg_right _ (by positivity)
  let V := (range (2^b)).filter fun v => odds v b = s ∧ (run v b : Z s) = r
  have j : (fiber A b s r).card ≤ V.card := by
    apply card_le_card_of_injOn (fun z => z%2^b)
    · intro z h
      obtain ⟨_,a,g⟩ := mem_filter.mp h
      have e := DeepFork.shadow (z%2^b) (z/2^b) b
      rw [Nat.mod_add_div] at e
      rw [e.1] at a
      rw [e.2,a] at g
      have w : ((3^s:ℕ) : Z s) = 0 := ZMod.natCast_self _
      rw [Nat.cast_add,Nat.cast_mul,w,zero_mul,add_zero] at g
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by positivity)),a,g⟩
    intro z a y u e
    obtain ⟨l,h⟩ := mem_Ico.mp (p b (mem_filter.mp a).1)
    obtain ⟨i,j⟩ := mem_Ico.mp (p b (mem_filter.mp u).1)
    change z%2^b = y%2^b at e
    rcases lt_or_eq_of_le (by omega : z ≤ 2^b) with v|v <;>
      rcases lt_or_eq_of_le (by omega : y ≤ 2^b) with w|w
    · rwa [Nat.mod_eq_of_lt v,Nat.mod_eq_of_lt w] at e
    · rw [Nat.mod_eq_of_lt v,w,Nat.mod_self] at e;omega
    · rw [Nat.mod_eq_of_lt w,v,Nat.mod_self] at e;omega
    · exact v.trans w.symm
  have h : ((fiber A b s r).card:ℝ) ≤ V.card := by exact_mod_cast j
  apply h.trans
  simp [V,hit]

theorem price (p : Bounded A) (B : Finset ℕ) (s : ℕ) (r : Z s) :
    load A B s r ≤ 2*P s r := by
  let T := B.sup id + 1
  have u : B ⊆ range T := fun b h => mem_range.mpr
    (Nat.lt_succ_of_le (le_sup (f:=id) h))
  apply (sum_le_sum fun b _ => charge (s:=s) (b:=b) (r:=r) p).trans
  apply le_trans _ (SyracuseOccupation.bound T s r)
  apply sum_le_sum_of_subset_of_nonneg u
  intro b _ _
  unfold law
  apply div_nonneg _ (by positivity)
  apply sum_nonneg
  intro v _
  unfold hit
  split <;> norm_num

theorem line (A : Family) (b s : ℕ) :
    ∑ r : Z s, ((fiber A b s r).card:ℝ)/2^b =
      (((A b).filter fun z => odds z b = s).card:ℝ)/2^b := by
  rw [←sum_div]
  congr 1
  have e := sum_fiberwise_of_maps_to (s:=(A b).filter fun z => odds z b = s)
    (g:=fun z => (run z b : Z s)) (t:=univ) (fun _ _ => mem_univ _) (fun _ => (1:ℝ))
  simpa [fiber,filter_filter] using e

#print axioms price
end
end ResidueLoad
