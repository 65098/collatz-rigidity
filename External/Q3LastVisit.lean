-- Lean 4.30.0-rc2. The finite-window counting steps of Q3_LAST_EXIT.
import PeriodVisits
namespace Q3LastVisit
open Finset Classical
noncomputable section
variable (T : ℕ → ℕ) (A : Finset ℕ)
def gate (n : ℕ) := A.filter fun y => ∀ j, 0<j → j≤n → T^[j] y ∉ A

theorem once (n x : ℕ) :
    (PeriodVisits.hits T (gate T A n) n x).card ≤ 1 := by
  have f (i j : ℕ) (I : i∈PeriodVisits.hits T (gate T A n) n x)
      (J : j∈PeriodVisits.hits T (gate T A n) n x) : i≤j := by
    by_contra! u
    have r := mem_range.mp (mem_filter.mp I).1
    apply (mem_filter.mp (mem_filter.mp J).2).2 (i-j) (by omega) (by omega)
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel u.le]
    exact (mem_filter.mp (mem_filter.mp I).2).1
  exact card_le_one.mpr fun i I j J => (f i j I J).antisymm (f j i J I)

theorem offset (B : Finset ℕ) (j x : ℕ) :
    (B.filter fun n => j≤n ∧ T^[n-j] x ∈ gate T A n).card ≤ A.card := by
  let S := B.filter fun n => j≤n ∧ T^[n-j] x ∈ gate T A n
  let f := fun n => T^[n-j] x
  have p (n) (N : n∈S) := (mem_filter.mp N).2
  have le (m) (M : m∈S) (n) (N : n∈S) (e : f m=f n) : n≤m := by
    by_contra! h
    have t := (p m M).1
    apply (mem_filter.mp (p n N).2).2 (n-m) (by omega) (by omega)
    unfold f at e
    rw [←e,←Function.iterate_add_apply,show n-m+(m-j)=n-j by omega]
    exact (mem_filter.mp (p n N).2).1
  have inj : Set.InjOn f S := fun m M n N e => (le n N m M e.symm).antisymm (le m M n N e)
  change S.card≤_
  rw [←card_image_of_injOn inj]
  apply card_le_card
  intro y Y
  obtain ⟨n,N,rfl⟩ := mem_image.mp Y
  exact (mem_filter.mp (p n N).2).1

theorem last (x n : ℕ) (X : x∈A) (pos : 0<n)
    (skip : ∀ j,n≤j → j<2*n → T^[j] x∉A) :
    ∃ i<n,T^[i] x∈gate T A n := by
  let S := (range n).filter fun i => T^[i] x∈A
  have s : S.Nonempty := ⟨0,mem_filter.mpr ⟨mem_range.mpr pos,X⟩⟩
  let m := S.max' s
  obtain ⟨r,h⟩ := mem_filter.mp (show m∈S from max'_mem _ _)
  have l := mem_range.mp r
  refine ⟨m,l,mem_filter.mpr ⟨h,?_⟩⟩
  intro j p q
  rw [← Function.iterate_add_apply]
  by_cases e : j+m<n
  · intro w
    have u : j+m≤m := le_max' S _ (mem_filter.mpr ⟨mem_range.mpr e,w⟩)
    omega
  exact skip _ (by omega) (by omega)
theorem many (B : Finset ℕ) (x : ℕ) (X : x∈A)
    (inj : Function.Injective (fun j : ℕ => T^[j] x))
    (pos : ∀ n∈B,0<n) (sep : ∀ m∈B,∀ n∈B,m<n → 2*m≤n) :
    B.card ≤ (B.filter fun n => ∃ i<n,T^[i] x∈gate T A n).card + A.card := by
  let W := B.filter fun n => ∃ i<n,T^[i] x∈gate T A n
  let S := B \ W
  have f (n) (N : n∈S) : ∃ j,n≤j ∧ j<2*n ∧ T^[j] x∈A := by
    obtain ⟨m,u⟩ := mem_sdiff.mp N
    by_contra! e
    exact u (mem_filter.mpr ⟨m,last T A x n X (pos n m) e⟩)
  choose! j a b c using f
  let g := fun n => T^[j n] x
  have le (m) (M : m∈S) (n) (N : n∈S) (e : g m=g n) : n≤m := by
    by_contra! h
    have := sep m (mem_sdiff.mp M).1 n (mem_sdiff.mp N).1 h
    have w : j m=j n := inj e
    have := b m M
    have := a n N
    omega
  have v : Set.InjOn g S := fun m M n N e => (le n N m M e.symm).antisymm (le m M n N e)
  have l : S.card≤A.card := by
    rw [←card_image_of_injOn v]
    apply card_le_card
    intro y Y
    obtain ⟨n,N,rfl⟩ := mem_image.mp Y
    exact c n N
  exact (card_le_card_sdiff_add_card (s:=B) (t:=W)).trans
    ((Nat.add_le_add_right l W.card).trans (Nat.add_comm _ _).le)
#print axioms many
#print axioms once
#print axioms offset
#print axioms last
end
end Q3LastVisit
