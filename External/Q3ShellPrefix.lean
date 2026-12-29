-- Lean 4.30.0-rc2
import Q3ShellCount
namespace Q3ShellPrefix
open Finset CrossScale
open Clock24 hiding cut
open Q3ShellCount

theorem geometric (H : ℕ) : (∑ h ∈ range H, 2^cut h : ℕ) ≤ 4*2^cut H := by
  induction H using Nat.strong_induction_on with
  | h H ih =>
    match H with
    | 0 => decide
    | 1 => decide
    | h+2 =>
      rw [sum_range_succ, sum_range_succ]
      have t := ih h (by omega)
      have a : 2^cut h*2 ≤ 2^cut (h+2) := by
        rw [← pow_succ]
        exact Nat.pow_le_pow_right (by decide) (by unfold cut Q3ParityShell.cut; omega)
      have b : 2^cut (h+1) ≤ 2^cut (h+2) :=
        Nat.pow_le_pow_right (by decide) (by unfold cut Q3ParityShell.cut; omega)
      omega

theorem late {x : ℕ → ℕ} {S : Finset ℕ} {h : ℕ}
    (e : ∀ i∈S, ∀ j∈S, i<j → run (x i) h = run (x j) h → ∀ k∈S, k≤ j + h) :
    S.card ≤ (S.image (fun i => run (x i) h)).card + (h+1) := by
  obtain z|z := S.eq_empty_or_nonempty
  · simp [z]
  let m := S.max' z
  let T := S.filter fun i => i+h<m
  have cov : S ⊆ T ∪ Ico (m-h) (m+1) := by
    intro i u
    have v : i≤m := le_max' _ _ u
    simp only [mem_union,T,mem_filter,mem_Ico]
    by_cases t : i+h<m
    · exact Or.inl ⟨u,t⟩
    · exact Or.inr (by omega)
  have inj : Set.InjOn (fun i => run (x i) h) T := by
    intro i u j v q
    obtain ⟨a,b⟩ := mem_filter.mp u
    obtain ⟨c,d⟩ := mem_filter.mp v
    rcases lt_trichotomy i j with r|r|r
    · exact False.elim ((e i a j c r q m (max'_mem S z)).not_gt d)
    · exact r
    · exact False.elim ((e j c i a r q.symm m (max'_mem S z)).not_gt b)
  have t := (card_le_card cov).trans (card_union_le ..)
  rw [Nat.card_Ico, ←card_image_of_injOn inj] at t
  have w := card_le_card (image_mono (f:=fun i => run (x i) h) (filter_subset (fun i => i+h<m) S))
  change (T.image _).card ≤ _ at w
  omega

theorem aggregate {x : ℕ → ℕ} {S : Finset ℕ} {H : ℕ}
    (p : ∀ i∈S, 0<x i ∧ x i<2^H)
    (e : ∀ h<H, ∀ i∈S, x i∈box h → ∀ j∈S, x j∈box h →
      i<j → run (x i) h = run (x j) h → ∀ k∈S, k≤ j + h) :
    S.card ≤ 32*2^cut H := by
  let T := fun h => S.filter fun i => x i∈box h
  have cov : S ⊆ (range H).biUnion T := by
    intro i u
    obtain ⟨a,b⟩ := p i u
    have l := Nat.log2_self_le a.ne'
    have v : (x i).log2 < H := lt_of_not_ge fun r =>
      b.not_ge ((Nat.le_log2 a.ne').mp r)
    exact mem_biUnion.mpr ⟨_,mem_range.mpr v,mem_filter.mpr ⟨u,mem_Ico.mpr
      ⟨l,lt_of_not_ge fun r => (Nat.le_log2 a.ne').mpr r |>.not_gt (Nat.lt_succ_self _)⟩⟩⟩
  refine ((card_le_card cov).trans card_biUnion_le).trans ?_
  calc
    _ ≤ ∑ h ∈ range H, 8*2^cut h := by
      refine sum_le_sum fun h v => ?_
      have t := indexed (S:=T h) (h:=h) (R:=h+1) x (fun _ u => (mem_filter.mp u).2)
        (late (fun i u j w r q k f => e h (mem_range.mp v) i (mem_filter.mp u).1
          (mem_filter.mp u).2 j (mem_filter.mp w).1 (mem_filter.mp w).2 r q k (mem_filter.mp f).1))
      have a : cut h < 2^cut h := Nat.lt_two_pow_self
      have b : h ≤ 2*cut h+1 := by unfold cut Q3ParityShell.cut; omega
      omega
    _ ≤ _ := by rw [←mul_sum]; have := geometric H; omega
#print axioms aggregate
end Q3ShellPrefix
