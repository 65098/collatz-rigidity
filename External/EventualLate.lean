import FloorAtomTail
import Q1HitClock

/-! A fixed eventual lower barrier can be read from the tail minimum
at one common clock on all sufficiently high ready shells. -/
namespace EventualLate
open Finset FloorAtomTail Q3ShellCount CrossScale Clock24 MinOrdinary

def late (N x : ℕ) : Prop := ∃ i, N ≤ minimum (run x i)

theorem tail (x i : ℕ) : minimum x ≤ minimum (run x i) := by
  unfold minimum
  rw [←shifted]
  exact min_le x _

theorem mono (x : ℕ) {i j : ℕ} (p : i ≤ j) :
    minimum (run x i) ≤ minimum (run x j) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le p
  rw [shifted]
  exact tail _ _

theorem invariant (N x j : ℕ) : late N (run x j) ↔ late N x := by
  constructor
  · rintro ⟨i,e⟩
    exact ⟨j+i,by rwa [shifted]⟩
  rintro ⟨i,e⟩
  exact ⟨i,by rw [←shifted]; exact e.trans (mono x (by omega))⟩

theorem stable (N x : ℕ) : late N (T x) ↔ late N x :=
  invariant N x 1

theorem deadline (N : ℕ) : ∃ K, ∀ b<N, late N b → ∀ i≥K, N ≤ minimum (run b i) := by
  have a : ∀ b : ℕ, late N b → ∃ i, N ≤ minimum (run b i) := fun _ u => u
  choose! f q using a
  refine ⟨(range N).sup f,?_⟩
  intro b u t i l
  exact (q b t).trans (mono b ((le_sup (mem_range.mpr u)).trans l))

theorem uniform (N : ℕ) : ∃ H, ∀ h≥H, ∀ x∈box h, ready x →
    ∀ t≥5*(h+1), (N≤minimum (run x t) ↔ late N x) := by
  obtain ⟨K,d⟩ := deadline N
  refine ⟨10*K,?_⟩
  intro h l x b r t u
  refine ⟨fun p => ⟨t,p⟩,?_⟩
  intro p
  obtain ⟨j,f,_,_,v⟩ := r
  by_cases e : N ≤ run x j
  · apply le_trans _ (tail x t)
    exact e.trans (f.1 _)
  obtain ⟨w,y⟩ := mem_Ico.mp b
  have z := Q1HitClock.logBound ((Nat.two_pow_pos _).trans_le w) y
  have a : (100:ℝ)*j ≤ 482*(h+1:ℕ) := by
    linarith only [v.1,z,Nat.cast_nonneg (α:=ℝ) (h+1)]
  have s : 100*j ≤ 482*(h+1) := by exact_mod_cast a
  have k := d (run x j) (lt_of_not_ge e) ((invariant N x j).mpr p) (t-j) (by omega)
  rwa [←shifted,Nat.add_sub_of_le (by omega : j≤t)] at k

#print axioms stable
#print axioms deadline
#print axioms uniform
end EventualLate
