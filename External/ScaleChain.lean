import ScaleJoin
namespace ScaleChain
open Finset Classical CrossScale ScaleAtom ScaleJoin
noncomputable section
variable {M N r : ℕ} {A : Finset ℕ}

def chain (A : Finset ℕ) : ℕ → Finset ℕ
  | 0 => climb A
  | r+1 => ((chain A r).image T) ∩ climb A

theorem sub (A : Finset ℕ) (r : ℕ) : chain A r ⊆ climb A := by
  cases r
  · exact Subset.rfl
  exact inter_subset_right

theorem residue {x : ℕ} (p : x ∈ chain A r) : 3^r ∣ x+1 := by
  induction r generalizing x with
  | zero => simp
  | succ r ih =>
    obtain ⟨y,a,rfl⟩ := mem_image.mp (mem_inter.mp p).1
    have q := (mem_filter.mp (sub A r a)).2
    have v : 2*(T y+1)=3*(y+1) := by unfold T;split <;> omega
    apply (Nat.Coprime.pow_left (r+1) (by decide : Nat.Coprime 3 2)).dvd_of_dvd_mul_left
    rw [v,pow_succ']
    exact Nat.mul_dvd_mul_left _ (ih a)

theorem sparse (u : NetGraph.legal N A) (r : ℕ) : (chain A r).card ≤ N/3^r := by
  apply le_trans _ (show (Icc 1 (N/3^r)).card ≤ N/3^r by simp [Nat.card_Icc])
  apply card_le_card_of_injOn (fun x => (x+1)/3^r)
  · intro x a
    have g := mem_range.mp (u.1 (mem_filter.mp (sub A r a)).1)
    have t := Nat.div_mul_cancel (residue a)
    apply mem_Icc.mpr
    dsimp only
    exact ⟨Nat.pos_of_ne_zero fun h => by rw [h,zero_mul] at t;omega,
      Nat.div_le_div_right (by omega)⟩
  intro x a y b e
  have t := Nat.div_mul_cancel (residue a)
  dsimp only at e
  rw [e,Nat.div_mul_cancel (residue b)] at t
  omega

theorem peel (u : atom N A) (r : ℕ) :
    (chain A r).card ≤ (chain A (r+1)).card + ((joins A).card + 1) := by
  have inj : Set.InjOn T (chain A r) := by
    intro x a y b h
    have := (mem_filter.mp (sub A r a)).2
    have := (mem_filter.mp (sub A r b)).2
    unfold T at h;split at h <;> split at h <;> omega
  have f : (chain A r).image T ⊆ chain A (r+1) ∪ (joins A ∪ (exits N A).image T) := by
    intro y v
    obtain ⟨x,a,rfl⟩ := mem_image.mp v
    obtain ⟨b,c⟩ := mem_filter.mp (sub A r a)
    by_cases z : N ≤ T x
    · exact mem_union_right _ (mem_union_right _ (mem_image_of_mem T (mem_filter.mpr ⟨b,z⟩)))
    have q := (u.1.2.2.2 x (mem_range.mp (u.1.1 b)) (lt_of_not_ge z)).mpr b
    by_cases h : T x%2=1
    · exact mem_union_left _ (mem_inter.mpr ⟨mem_image_of_mem T a,mem_filter.mpr ⟨q,h⟩⟩)
    exact mem_union_right _ (mem_union_left _ (mem_filter.mpr
      ⟨q,by unfold T at h ⊢;split <;> split at h <;> omega⟩))
  rw [←card_image_of_injOn inj]
  exact ((card_le_card f).trans (card_union_le ..)).trans
    (Nat.add_le_add_left ((card_union_le ..).trans
      (Nat.add_le_add_left (card_image_le.trans (ScaleJoin.one u)) _)) _)

theorem bound (u : atom (2*M) A) (r : ℕ) :
    (ScaleAtom.top M A).card ≤ r*((joins A).card+1) + 2*M/3^r := by
  have v (i : ℕ) : (climb A).card ≤ i*((joins A).card+1) + (chain A i).card := by
    induction i with
    | zero => simp [chain]
    | succ i ih =>
      rw [Nat.succ_mul]
      have := peel u i
      omega
  rw [columns u.1]
  exact (v r).trans (Nat.add_le_add_left (sparse u.1 r) _)
#print axioms bound
end
end ScaleChain
