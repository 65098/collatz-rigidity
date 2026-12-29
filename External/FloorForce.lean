import FloorTime
import Density

/-! Positive lower density forces uniformly many timely first crossings
outside every sufficiently small prescribed list. -/
namespace FloorForce
open Finset Filter Topology FloorAll Q3ShellCount CrossScale GateTest
noncomputable section

def bad (h : ℕ) : Finset ℕ := by
  classical
  exact (box h).filter fun b => ¬Converges b

theorem size (h : ℕ) : (bad h).card = FoldShell.sum FoldShell.live (2^h) (2^h) := by
  classical
  have eq (v : ℕ → ℕ) (m : ℕ) : OddCharge.bill v m = ∑ i ∈ range m, v i := by
    induction m with
    | zero => rfl
    | succ m ih => rw [OddCharge.bill,ih,sum_range_succ]
  have d : (bad h).card = ∑ b ∈ box h, FoldShell.live b := by
    rw [show (bad h).card = ∑ _i ∈ bad h, 1 by simp]
    unfold bad
    rw [sum_filter]
    apply sum_congr rfl
    intro i _
    by_cases e : ∃ j, run i j=1 <;> simp [FoldShell.live,Converges,e]
  rw [d,box,sum_Ico_eq_sum_range,FoldShell.sum,eq,
    show 2^(h+1)-2^h=2^h by rw [pow_succ]; omega]

theorem lower (a : ∃ x, 0<x ∧ ¬Converges x) :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ h : ℕ in atTop, 3*c ≤ ((bad h).card:ℝ)/2^h := by
  obtain ⟨C,N,t⟩ := CollatzDensity.shellDensity a
  refine ⟨1/(3*((C:ℝ)+1)),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop N] with h hh
  have v : (2:ℝ)^h ≤ (C:ℝ)*(bad h).card := by
    rw [size]
    exact_mod_cast t (2^h) (hh.trans Nat.lt_two_pow_self.le)
  field_simp
  nlinarith [Nat.cast_nonneg (α:=ℝ) (bad h).card]

def escaped (h k : ℕ) (E : Finset ℕ) := bad h \ (late h k ∪ allHits h k E)

theorem force (a : ∃ x, 0<x ∧ ¬Converges x) :
    ∃ δ : ℝ, 0<δ ∧ ∃ K : ℕ, ∀ k ≥ K, ∀ h ≥ k, ∀ E : Finset ℕ,
      E ⊆ Ico (2^(k-1)) (2^k) → (E.card:ℝ)/2^k ≤ δ →
      δ < ((escaped h k E).card:ℝ)/2^h := by
  obtain ⟨c,p,v⟩ := lower a
  obtain ⟨K,η,t,f⟩ := FloorAll.uniform p
  obtain ⟨J,b⟩ := eventually_atTop.1 (v.and (fee_limit.eventually (gt_mem_nhds p)))
  refine ⟨min c η,lt_min p t,K+J+3,?_⟩
  intro k hk h hh E w y
  have q := f k (by omega) E w (y.trans (min_le_right ..)) h
  have u := (deadline (by omega : 3≤k) h).trans_lt (b k (by omega)).2
  have d := (b h (by omega)).1
  have s : bad h ⊆ escaped h k E ∪ (late h k ∪ allHits h k E) := by
    intro z hz
    by_cases m : z ∈ late h k ∪ allHits h k E
    · exact mem_union.mpr (.inr m)
    exact mem_union.mpr (.inl (mem_sdiff.mpr ⟨hz,m⟩))
  have j := (card_le_card s).trans ((card_union_le ..).trans (Nat.add_le_add_left (card_union_le ..) _))
  have e := div_le_div_of_nonneg_right (Nat.cast_le.mpr j) (by positivity : (0:ℝ) ≤ 2^h)
  rw [Nat.cast_add,Nat.cast_add,add_div,add_div] at e
  exact (min_le_left c η).trans_lt (by linarith only [e,d,q,u])

theorem cross {h k b : ℕ} {E : Finset ℕ} (r : 0<k) (d : k≤h)
    (a : b ∈ escaped h k E) :
    b ∈ box h ∧ ¬Converges b ∧ ∃ j ≤ 10*h+18,
      (∀ i<j, 2^k ≤ run b i) ∧ run b j ∈ Ico (2^(k-1)) (2^k) ∧
      run b j ∉ E ∧ ¬Converges (run b j) := by
  classical
  obtain ⟨m,n⟩ := mem_sdiff.mp a
  obtain ⟨u,v⟩ := mem_filter.mp (show b ∈ bad h from m)
  have z : ¬wait k h b := fun w => n (mem_union.mpr (.inl
    (show b ∈ late h k from mem_filter.mpr ⟨u,w⟩)))
  unfold wait at z
  push Not at z
  obtain ⟨s,t,l⟩ := z
  have e : ∃ j, run b j < 2^k := ⟨s,l⟩
  let j := Nat.find e
  have g : ∀ i < j, 2^k ≤ run b i := fun i hi => le_of_not_gt (Nat.find_min e hi)
  have p := Nat.find_spec e
  refine ⟨u,v,j,(Nat.find_min' e l).trans t,g,mem_Ico.mpr ⟨?_,p⟩,?_,
    fun c => v ((WordCover.reach b j).mpr c)⟩
  · change 2^(k-1) ≤ run b j
    revert g
    cases j with
    | zero => intro g; exact (Nat.pow_le_pow_right (by decide : 0<2) (by omega : k-1 ≤ h)).trans (mem_Ico.mp u).1
    | succ q =>
      intro g
      have w := g q (by omega)
      rw [show k=k-1+1 by omega,pow_succ] at w
      rw [run.eq_2]
      unfold T
      split <;> omega
  intro he
  exact n (mem_union.mpr (.inr (show b ∈ allHits h k E from
    mem_filter.mpr ⟨u,j,he,g⟩)))

#print axioms force
#print axioms cross
end
end FloorForce
