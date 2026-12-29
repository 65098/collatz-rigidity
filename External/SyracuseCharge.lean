import SyracuseReach
namespace SyracuseCharge
open Finset Classical Clock24 CrossScale NearLanding NearSites SyracuseLift
open PooledSource NearColumns ColumnKernel
noncomputable section
variable {n k H b x j c : ℕ}

theorem pay (p : 2 ≤ k) (d : 20*k ≤ 100*n) (e : k*k ≤ n) (w : 200*j ≤ k)
    (big : 2^((A c+1)*(A c+1)) ≤ n) (B : b ∈ cuts (j+n) k) :
    (core n k H c).card ≤ ∑ z ∈ sites (j+n) H k b, weight k (100*n-b) z := by
  let row := fun z t v => (core n k H c).filter fun x => run x t = z ∧ x%2^t=v
  have sub : core n k H c ⊆ (sites (j+n) H k b).biUnion fun z =>
      (range (20*k+1)).biUnion fun t => (range (2^t)).biUnion fun v => row z t v := by
    intro x X
    obtain ⟨t,T,Z⟩ := SyracuseReach.hit p d e w big B X
    exact mem_biUnion.mpr ⟨_,Z,mem_biUnion.mpr ⟨t,mem_range.mpr (by omega),
      mem_biUnion.mpr ⟨x%2^t,mem_range.mpr (Nat.mod_lt _ (Nat.two_pow_pos _)),
        mem_filter.mpr ⟨X,rfl,rfl⟩⟩⟩⟩
  apply ((card_le_card sub).trans card_biUnion_le).trans
  apply sum_le_sum
  intro z Z
  unfold weight
  apply card_biUnion_le.trans
  apply sum_le_sum
  intro t T
  have tt := mem_range.mp T
  apply card_biUnion_le.trans
  apply sum_le_sum
  intro v _
  rcases (row z t v).eq_empty_or_nonempty with h|⟨x,X⟩
  · simp [h]
  have size : (row z t v).card ≤ 1 := by
    apply card_le_one.mpr
    intro i I l L
    obtain ⟨_,a1,a2⟩ := mem_filter.mp I
    obtain ⟨_,b1,b2⟩ := mem_filter.mp L
    exact NearColumns.unique (a2.trans b2.symm) (a1.trans b1.symm)
  obtain ⟨X1,rfl,rfl⟩ := mem_filter.mp X
  have I := (mem_filter.mp (mem_filter.mp (mem_filter.mp X1).1).1).1
  obtain ⟨l,r⟩ := bounds (by omega : t ≤ 100*n) I
  obtain ⟨h,u⟩ := mem_Icc.mp (mem_filter.mp Z).1
  obtain ⟨b1,b2⟩ := mem_Icc.mp B
  have o := Nat.pow_le_pow_right (by decide : 0<2) (by omega : b ≤ b-1+1)
  rw [pow_succ] at o
  have g : b ∈ boxes n (100*n-b) t (x%2^t) :=
    mem_filter.mpr ⟨mem_Icc.mpr (by omega),l.trans u,by omega⟩
  have m : run x t % step t (x%2^t) = run (x%2^t) t % step t (x%2^t) := by
    rw [form,Nat.add_mul_mod_self_left]
  rw [inc,if_pos ⟨reduce (by omega) g,m⟩]
  exact size

theorem lower (p : 2 ≤ k) (d : 20*k ≤ 100*n) (e : k*k ≤ n) (w : 200*j ≤ k)
    (big : 2^((A c+1)*(A c+1)) ≤ n) (B : b ∈ cuts (j+n) k)
    (h : 2^(100*n) ≤ 16*c*(core n k H c).card) :
    (2:ℝ)^b ≤ 16*c* ∑ z ∈ sites (j+n) H k b, (weight k (100*n-b) z:ℝ)/2^(100*n-b) := by
  have u := h.trans (Nat.mul_le_mul_left _ (pay p d e w big B))
  rw [←sum_div,←mul_div_assoc,le_div_iff₀ (by positivity),←pow_add,
    Nat.add_sub_of_le (show b ≤ 100*n from by have := (mem_Icc.mp B).2;omega)]
  exact_mod_cast u
#print axioms lower
end
end SyracuseCharge
