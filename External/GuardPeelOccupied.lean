-- Lean 4.30.0-rc2. Count only actual occupied heights in the starting cylinder.
import GuardPeelRank
namespace GuardPeelOccupied
open GuardPeelHeight GuardPeelRank GuardMissEnergy GuardMissPair GuardMissPeel
open GuardPeelSpread IslandPortReturn Finset Classical
noncomputable section
variable (D : ActiveWalk.Budget) (P : Family)
def support (H i x : ℕ) := (range H).filter fun j => i<j ∧ (fiber P i x j).Nonempty
theorem budget {H F R n i x} (a : good P) (q : ℕ → ℕ)
    (u : ∀ t<n, rate D (q t) ≤ R t)
    (m : x∈stage P H F R n i) :
    ∑ t∈range n, ((q t)^2+1) ≤ (support P H i x).card := by
  induction n generalizing i x with
  | zero => simp
  | succ n ih =>
    let U := stage P H F R n
    let T := distant U (F n) i x H (q n)
    have r : (q n)^2 < T.card := rank D U (F n) i x
      (fun j y v => a.1 j y (sub P H F R n j v)) (a.2 i x (sub P H F R _ i m))
      H (q n) ((u n (by omega)).trans_lt (inside P H F R m).2.2)
    have s : T ⊆ support P H i x := by
      intro j h
      obtain ⟨p,b⟩ := mem_filter.mp (mem_filter.mp h).1
      have c : 0<(states U (F n) i x j).card := (Nat.two_pow_pos _).trans_le b
      obtain ⟨_,z⟩ := card_pos.mp c
      obtain ⟨y,v,_⟩ := mem_image.mp z
      obtain ⟨l,e⟩ := mem_filter.mp (mem_filter.mp v).1
      exact mem_filter.mpr ⟨(mem_filter.mp p).1,(mem_filter.mp p).2,y,
        mem_filter.mpr ⟨sub P H F R n j l,e⟩⟩
    have t := card_pos.mp (Nat.zero_le _ |>.trans_lt r)
    let j := T.max' t
    have z : j∈T := T.max'_mem t
    have b := (mem_filter.mp (mem_filter.mp z).1).2
    have c : 0<(states U (F n) i x j).card := (Nat.two_pow_pos _).trans_le b
    obtain ⟨_,h⟩ := card_pos.mp c
    obtain ⟨y,v,_⟩ := mem_image.mp h
    obtain ⟨l,e⟩ := mem_filter.mp (mem_filter.mp v).1
    have o := ih (fun t g => u t (by omega)) l
    have f := (mem_filter.mp (s z)).2.1
    have d : Disjoint (support P H j y) T := by
      apply disjoint_left.mpr
      intro k p w
      exact ((mem_filter.mp p).2.1).not_ge (T.le_max' k w)
    have g : support P H j y ∪ T ⊆ support P H i x := by
      apply union_subset _ s
      intro k p
      obtain ⟨w,h,b,lb⟩ := mem_filter.mp p
      obtain ⟨r0,a0⟩ := mem_filter.mp lb
      exact mem_filter.mpr ⟨w,f.trans h,b,mem_filter.mpr ⟨r0,by
        rw [← e,← a0,Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (Nat.succ_le_succ f.le))]⟩⟩
    have cap := card_le_card g
    rw [card_union_of_disjoint d] at cap
    rw [sum_range_succ]
    exact (Nat.add_le_add o r).trans cap
#print axioms budget
end
end GuardPeelOccupied
