import FloorJoint

/-! Compare a joint residual to the empty list at the lowest threshold.
Only the identity needs the lists to lie below their thresholds. -/
namespace FloorCollapse
open Clock24 Finset FloorTable FloorJoint FloorBarrier CrossScale ChargeLanding Q3ShellCount
variable {h K k b i j m n : ℕ} {D F : Finset ℕ} {E : ℕ → Finset ℕ}
  {d u : ℕ → ℕ}

theorem witness (p : b ∈ miss h k n F) :
    b ∈ box h ∧ ∃ j ∈ times h k n b, run b j ∉ F := by
  obtain ⟨a,e⟩ := mem_filter.mp p
  obtain ⟨y,w,g⟩ := Finset.not_subset.mp e
  obtain ⟨j,t,rfl⟩ := mem_image.mp w
  exact ⟨a,j,t,g⟩

theorem earlier (l : 0<K) (a : K≤k) (t : k≤h) (e : n≤m)
    (w : b ∈ box h) (p : j ∈ times h K m b) :
    ∃ i ≤ j, i ∈ times h k n b := by
  obtain ⟨z,g,y,q⟩ := mem_filter.mp p
  have x := (mem_Ico.mp y).2.trans_le (Nat.pow_le_pow_right (by decide : 0<2) a)
  have r : ∃ s, run b s < 2^k := ⟨j,x⟩
  let i := Nat.find r
  have u : i ≤ j := Nat.find_min' r x
  have v : ∀ s < i, 2^k ≤ run b s := fun s hs => le_of_not_gt (Nat.find_min r hs)
  refine ⟨i,u,mem_filter.mpr ⟨mem_range.mpr (u.trans_lt (mem_range.mp z)),
    fun s hs => v s (mem_range.mp hs),mem_Ico.mpr ⟨?_,Nat.find_spec r⟩,?_⟩⟩
  · change 2^(k-1) ≤ run b i
    revert v
    cases i with
    | zero => exact fun _ => (Nat.pow_le_pow_right (by decide : 0<2)
        (by omega : k-1≤h)).trans (mem_Ico.mp w).1
    | succ i =>
      intro v
      have f := v i (by omega)
      rw [show k=k-1+1 by omega,pow_succ] at f
      rw [run.eq_2]
      unfold T
      split <;> omega
  rw [unproved,decide_eq_true_eq] at q ⊢
  intro s
  obtain ⟨t,ht,d⟩ := mem_image.mp s
  have f := mem_range.mp ht
  rw [←shifted] at d
  by_cases c : i+t<j
  · have z := g (i+t) (mem_range.mpr c)
    have y : 1 < (2:ℕ)^K := one_lt_pow₀ (by decide) l.ne'
    omega
  exact q (mem_image.mpr ⟨i+t-j,mem_range.mpr (by omega),by
    rw [←shifted,show j+(i+t-j)=i+t by omega,d]⟩)

theorem cover (l : 0<K) (a : D ⊆ Icc K h) (e : ∀ k ∈ D, d k ≤ m) :
    miss h K m ∅ ⊆ joint h D E d ∪ blocked h D E := by
  classical
  intro b hb
  by_cases g : b ∈ blocked h D E
  · exact mem_union.mpr (.inr g)
  obtain ⟨w,j,p,_⟩ := witness hb
  refine mem_union.mpr (.inl (mem_filter.mpr ⟨w,?_⟩))
  intro k hk
  obtain ⟨r,t⟩ := mem_Icc.mp (a hk)
  obtain ⟨i,_,v⟩ := earlier l r t (e k hk) w p
  refine mem_filter.mpr ⟨w,fun sub => g (mem_biUnion.mpr ⟨k,hk,?_⟩)⟩
  exact mem_filter.mpr ⟨w,i,sub (mem_image.mpr ⟨i,v,rfl⟩),
    fun s hs => (mem_filter.mp v).2.1 s (mem_range.mpr hs)⟩

theorem atLowest (g : K ∈ D) : joint h D E d ⊆ miss h K (d K) ∅ := by
  intro b hb
  obtain ⟨w,j,p,_⟩ := witness ((mem_filter.mp hb).2 K g)
  exact mem_filter.mpr ⟨w,fun sub => notMem_empty _ (sub (mem_image.mpr ⟨j,p,rfl⟩))⟩

theorem disjoint (w : ∀ k ∈ D, E k ⊆ shell k) :
    Disjoint (joint h D E d) (blocked h D E) := by
  classical
  apply Finset.disjoint_left.mpr
  intro b p q
  obtain ⟨k,g,x⟩ := mem_biUnion.mp q
  obtain ⟨_,i,s,n⟩ := witness ((mem_filter.mp p).2 k g)
  obtain ⟨_,v,y,_⟩ := mem_filter.mp s
  obtain ⟨_,j,t,c⟩ := mem_filter.mp (show b ∈ FloorAll.allHits h k (E k) from x)
  rcases lt_trichotomy i j with a|a|a
  · exact (mem_Ico.mp y).2.not_ge (c i a)
  · exact n (a.symm ▸ t)
  · exact (mem_Ico.mp (w k g t)).2.not_ge (v j (mem_range.mpr a))

theorem collapse (l : 0<K) (a : D ⊆ Icc K h) (e : ∀ k ∈ D, d k ≤ m)
    (w : ∀ k ∈ D, E k ⊆ shell k) (g : K ∈ D) (q : d K = m) :
    joint h D E d = miss h K m ∅ \ blocked h D E := by
  apply Subset.antisymm
  · intro b hb
    exact mem_sdiff.mpr ⟨q ▸ atLowest g hb,Finset.disjoint_left.mp (disjoint w) hb⟩
  intro b hb
  obtain ⟨p,n⟩ := mem_sdiff.mp hb
  exact (mem_union.mp (cover (E:=E) l a e p)).resolve_right n

theorem ratio (l : 0<K) (a : D ⊆ Icc K h) (e : ∀ k ∈ D, d k ≤ m)
    (v : valid D E u) :
    ((miss h K m ∅).card:ℝ)/2^h ≤ ((joint h D E d).card:ℝ)/2^h + fee D E u := by
  have c := (card_le_card (cover (E:=E) l a e)).trans (card_union_le ..)
  have z := div_le_div_of_nonneg_right (Nat.cast_le.mpr c) (by positivity : (0:ℝ) ≤ 2^h)
  rw [Nat.cast_add,add_div] at z
  exact z.trans (add_le_add le_rfl (FloorBarrier.union v h))

#print axioms earlier
#print axioms cover
#print axioms atLowest
#print axioms collapse
#print axioms ratio
end FloorCollapse
