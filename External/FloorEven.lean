import FloorTable

/-! Even-only sources fill the entire target support, irrespective of h. -/
namespace FloorTable
open Finset CrossScale Q3ShellCount
variable {k h y D : ℕ} {E : Finset ℕ}

theorem even (r : 0<k) (a : y ∈ shell k) (n : ℕ) :
    run (2^n*y) n = y ∧ ∀ i<n, 2^k ≤ run (2^n*y) i := by
  induction n with
  | zero => exact ⟨by simp [run],by intros; omega⟩
  | succ n ih =>
    have u : T (2^(n+1)*y) = 2^n*y := by
      rw [pow_succ',mul_assoc]
      simp [T]
    refine ⟨by rw [FloorAll.shift,u,ih.1],?_⟩
    intro i hi
    cases i with
    | zero =>
      rw [run,pow_succ',mul_assoc,show k=k-1+1 by omega,pow_succ']
      exact Nat.mul_le_mul_left 2 ((mem_Ico.mp a).1.trans (Nat.le_mul_of_pos_left _
        (Nat.two_pow_pos n)))
    | succ i =>
      rw [FloorAll.shift,u]
      exact ih.2 i (by omega)

theorem witness (r : 0<k) (l : k≤h) (a : y ∈ shell k) (d : unproved D y) :
    2^(h-k+1)*y ∈ box h ∧ y ∈ row h k D (2^(h-k+1)*y) := by
  obtain ⟨e,v⟩ := even r a (h-k+1)
  constructor
  · obtain ⟨t,u⟩ := mem_Ico.mp a
    have z := Nat.mul_le_mul_left (2^(h-k+1)) t
    have j := Nat.mul_lt_mul_of_pos_left u (Nat.two_pow_pos (h-k+1))
    rw [←pow_add,show h-k+1+(k-1)=h by omega] at z
    rw [←pow_add,show h-k+1+k=h+1 by omega] at j
    exact mem_Ico.mpr ⟨z,j⟩
  refine mem_image.mpr ⟨_,mem_filter.mpr ⟨mem_range.mpr (by omega),?_,by rw [e]; exact a,by rw [e]; exact d⟩,e⟩
  exact fun i hi => v i (mem_range.mp hi)

theorem full (r : 0<k) (l : k≤h) :
    points h k D = (shell k).filter (fun y => unproved D y) := by
  ext y
  constructor
  · intro m
    obtain ⟨b,_,e⟩ := mem_biUnion.mp m
    obtain ⟨j,v,rfl⟩ := mem_image.mp e
    exact mem_filter.mpr (mem_filter.mp v).2.2
  intro m
  obtain ⟨a,d⟩ := mem_filter.mp m
  exact mem_biUnion.mpr ⟨_,witness r l a d⟩

theorem necessary (r : 0<k) (l : k≤h) :
    (points h k D \ E).card ≤ (miss h k D E).card := by
  rw [full r l]
  apply card_le_card_of_injOn (fun y => 2^(h-k+1)*y)
  · intro y hy
    obtain ⟨m,n⟩ := mem_sdiff.mp hy
    obtain ⟨a,d⟩ := mem_filter.mp m
    obtain ⟨t,u⟩ := witness r l a d
    exact mem_filter.mpr ⟨t,fun v => n (v u)⟩
  exact fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) e

#print axioms full
#print axioms necessary
end FloorTable
