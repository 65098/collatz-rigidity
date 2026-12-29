import FloorCollapse
import FloorClock

/-! Direct bounded nonarrival versus finite first-passage tables. -/
namespace FloorRaw
open Finset Q3ShellCount CrossScale Clock24 FloorTable FloorAll FloorClock
variable {h k t K : ℕ} {F : Finset ℕ}

theorem activeShift (l : 0 < k) (L : k≤h) : miss h k t F ⊆ misses h (t+(h-k)+1) := by
  intro b p
  obtain ⟨m,r⟩ := mem_filter.mp p
  refine mem_filter.mpr ⟨m,?_⟩
  obtain ⟨y,hy,_⟩ := not_subset.mp r
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
  obtain ⟨_,f,g,u⟩ := mem_filter.mp hi
  have z := FloorFar.duration (u:=h-k) (k:=k)
    (by rw [Nat.add_sub_of_le L];exact (mem_Ico.mp m).1 : 2^(k+(h-k)) ≤ b) (mem_Ico.mp g).2
  rw [unproved,decide_eq_true_eq] at u
  intro e
  obtain ⟨j,hj,a⟩ := mem_image.mp e
  have v := mem_range.mp hj
  have d : i ≤ j := by
    by_contra! w
    have s := f j (mem_range.mpr w)
    have : 1 < 2^k := one_lt_pow₀ (by decide) l.ne'
    omega
  exact u (mem_image.mpr ⟨j-i,mem_range.mpr (by omega),
    by rw [←shifted,Nat.add_sub_of_le d,a]⟩)

theorem delayed (l : 0 < k) (a : k≤h) :
    misses h (t+10*h+18) ⊆ miss h k t ∅ ∪ late h k := by
  classical
  intro b hb
  obtain ⟨m,u⟩ := mem_filter.mp hb
  by_cases r : wait k h b
  · exact mem_union.mpr (.inr (mem_filter.mpr ⟨m,r⟩))
  unfold wait at r
  push Not at r
  obtain ⟨s,v,g⟩ := r
  have q : ∃ i, run b i < 2^k := ⟨s,g⟩
  let j := Nat.find q
  have p : j ≤ 10*h+18 := (Nat.find_min' q g).trans v
  have f : ∀ i < j, 2^k ≤ run b i := fun i hi => le_of_not_gt (Nat.find_min q hi)
  refine mem_union.mpr (.inl (mem_filter.mpr ⟨m,fun c =>
    notMem_empty _ (c (mem_image.mpr ⟨j,?_,rfl⟩))⟩))
  refine mem_filter.mpr ⟨mem_range.mpr (by omega),fun i hi => f i (mem_range.mp hi),
    mem_Ico.mpr ⟨?_,Nat.find_spec q⟩,?_⟩
  · change 2^(k-1) ≤ run b j
    revert f
    cases j with
    | zero => intro _; exact (Nat.pow_le_pow_right (by decide : 0<2) (by omega : k-1≤h)).trans (mem_Ico.mp m).1
    | succ i =>
      intro f
      have w := f i (by omega)
      rw [show k=k-1+1 by omega,pow_succ] at w
      rw [run.eq_2]
      unfold T
      split <;> omega
  rw [unproved,decide_eq_true_eq]
  intro e
  obtain ⟨i,hi,g⟩ := mem_image.mp e
  have s := mem_range.mp hi
  exact u (mem_image.mpr ⟨j+i,mem_range.mpr (by omega),by rw [shifted,g]⟩)

theorem active (l : 0 < k) (a : k≤h) : miss h k t F ⊆ misses h t := by
  intro b hb
  obtain ⟨g,e⟩ := mem_filter.mp (activeShift l a hb)
  refine mem_filter.mpr ⟨g,fun p => e ?_⟩
  obtain ⟨i,hi,v⟩ := mem_image.mp p
  have r := mem_range.mp hi
  exact mem_image.mpr ⟨i,mem_range.mpr (by omega),v⟩

open FloorBarrier FloorJoint
variable {D : Finset ℕ} {E : ℕ → Finset ℕ} {d : ℕ → ℕ}

theorem jointDelayed (l : 0<K) (w : K≤h) (a : D ⊆ Icc K h) (e : ∀ k ∈ D, d k ≤ t) :
    misses h (t+10*h+18) ⊆ joint h D E d ∪ blocked h D E ∪ late h K := by
  intro b hb
  exact mem_union.mpr ((mem_union.mp (delayed l w hb)).imp_left (fun p => FloorCollapse.cover l a e p))

theorem jointActive (l : 0<K) (w : K≤h) (g : K ∈ D) :
    joint h D E d ⊆ misses h (d K) :=
  (FloorCollapse.atLowest g).trans (active l w)

theorem compare (l : 0<K) (w : K≤h) (a : D ⊆ Icc K h) (g : K ∈ D) :
    (misses h (D.sup d + 10*h+18)).card ≤
      (joint h D E d).card + (blocked h D E).card + (late h K).card ∧
    (joint h D E d).card ≤ (misses h (d K + (h-K)+1)).card := by
  refine ⟨?_,card_le_card ((FloorCollapse.atLowest g).trans (activeShift l w))⟩
  apply (card_le_card (jointDelayed (E:=E) (d:=d) l w a (fun k hk => le_sup hk))).trans
  exact (card_union_le ..).trans (Nat.add_le_add_right (card_union_le ..) _)

#print axioms activeShift
#print axioms active
#print axioms delayed
#print axioms jointDelayed
#print axioms jointActive
#print axioms compare
end FloorRaw
