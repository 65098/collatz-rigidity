import FloorBarrier
import FloorTable

/-! A simultaneous finite test. Every source in the residual set misses
the prescribed lists at all chosen barriers on that same trajectory. -/
namespace FloorJoint
open Finset Q3ShellCount FloorBarrier FloorTable Filter GateTest
variable {K h : ℕ} {D : Finset ℕ} {E : ℕ → Finset ℕ}

def joint (h : ℕ) (D : Finset ℕ) (E : ℕ → Finset ℕ) (d : ℕ → ℕ) : Finset ℕ :=
  (box h).filter fun b => ∀ k ∈ D, b ∈ miss h k (d k) (E k)

theorem survive (l : 0<K) (a : D ⊆ Icc K h) (d : ℕ → ℕ) :
    timely h K D E ⊆ joint h D E d := by
  intro b hb
  have z := avoid (mem_sdiff.mp hb).1
  apply mem_filter.mpr
  refine ⟨z.1,?_⟩
  intro k hk
  obtain ⟨r,t⟩ := mem_Icc.mp (a hk)
  obtain ⟨m,_,j,g,v,w,n,c⟩ := cross l hb hk r t
  refine mem_filter.mpr ⟨m,fun sub => n (sub (mem_image.mpr ⟨j,?_,rfl⟩))⟩
  refine mem_filter.mpr ⟨mem_range.mpr (by omega),?_,w,?_⟩
  · simpa using v
  rw [unproved,decide_eq_true_eq]
  intro p
  obtain ⟨i,_,e⟩ := mem_image.mp p
  exact c ⟨i,e⟩

def Test : Prop :=
  ∀ ε : ℝ, 0<ε → ∀ J : ℕ, ∃ K ≥ J, ∃ h ≥ K, ∃ D : Finset ℕ, D ⊆ Icc K h ∧
    ∃ E u d, valid D E u ∧ fee D E u < ε ∧ ((joint h D E d).card:ℝ)/2^h ≤ ε

theorem sufficient (s : Test) : ∀ x, 0<x → Converges x := by
  intro x p
  by_contra n
  obtain ⟨δ,b,J,r,t⟩ := prompt ⟨x,p,n⟩
  obtain ⟨K,m,h,l,D,a,E,u,d,v,q,w⟩ := s δ b J
  apply (t K m h l D E u v q).not_ge
  exact le_trans (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (card_le_card (survive (by omega : 0<K) a d))) (by positivity)) w

theorem criterion : Test ↔ ∀ x, 0<x → Converges x := by
  refine ⟨sufficient,?_⟩
  intro g ε p J
  have t := FloorNull.decay.const_mul 10
  rw [mul_zero] at t
  obtain ⟨k,r,q⟩ := ((eventually_ge_atTop (J+3)).and (t.eventually (gt_mem_nhds p))).exists
  obtain ⟨n,v⟩ := FloorTable.empty g k
  refine ⟨k,by omega,k,le_rfl,{k},by simp,fun _ => ∅,id,fun _ => n,?_,?_,?_⟩
  · intro i hi
    rw [mem_singleton.mp hi]
    exact ⟨by omega,by simp; omega,le_rfl,empty_subset _⟩
  · simpa [FloorBarrier.split] using q
  have e : joint k {k} (fun _ => ∅) (fun _ => n) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro b hb
    have m := (mem_filter.mp hb).2 k (mem_singleton_self _)
    have a := cover (h:=k) (k:=k) (D:=n)
    rw [v] at a
    exact notMem_empty b (a ▸ m)
  simpa [e] using p.le

#print axioms survive
#print axioms criterion
end FloorJoint
