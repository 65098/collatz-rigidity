-- Lean 4.30.0-rc2. Conditional local price for all finite lifts of one prefix.
import StripExtensions
import LockCover
namespace StripPrice
open StripExtensions IslandRestart Clock24 CrossScale Real Classical GuardClockTail
noncomputable section

def miss (n i x : ℕ) :=
  (Finset.range (2^n)).filter (fun t => breach n (run (x+2^i*t) i) n)

theorem scarce (n i x : ℕ) :
    ((miss n i x).card:ℝ)*exp (n/32768:ℝ) ≤ 2*2^n := by
  let A := (Finset.range (2^n)).filter (fun r => breach n (0+r) n)
  have l : (miss n i x).card≤A.card := by
    apply Finset.card_le_card_of_injOn (fun t => run (x+2^i*t) i%2^n)
    · intro t ht
      obtain ⟨_,u⟩ := Finset.mem_filter.mp ht
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (Nat.two_pow_pos n)),?_⟩
      simp only [zero_add]
      generalize run (x+2^i*t) i = z at *
      obtain ⟨j,hj,p⟩ := u
      refine ⟨j,hj,?_⟩
      have w := (DeepFork.shadow (z%2^n) (2^(n-j)*(z/2^n)) j).1
      rw [← mul_assoc,← pow_add,Nat.add_sub_of_le hj,Nat.mod_add_div] at w
      rwa [← w]
    · intro t a u b w
      have q := Finset.mem_range.mp (Finset.mem_filter.mp a).1
      have r := Finset.mem_range.mp (Finset.mem_filter.mp b).1
      change run (x+2^i*t) i % 2^n = run (x+2^i*u) i % 2^n at w
      rw [(DeepFork.shadow x t i).2,(DeepFork.shadow x u i).2] at w
      have c : Nat.Coprime (2^n) (3^odds x i) :=
        ((by decide : Nat.Coprime 2 3).pow_left _).pow_right _
      have y : t%2^n=u%2^n :=
        Nat.ModEq.cancel_left_of_coprime c (Nat.ModEq.add_left_cancel' (run x i) w)
      rwa [Nat.mod_eq_of_lt q,Nat.mod_eq_of_lt r] at y
  apply (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr l) (exp_pos _).le).trans
  have w := GuardClockTail.count n 0
  have a : (PrimitiveRoots.tally (fun j => breach n (0+j) n) (2^n):ℝ) = A.card := by
    unfold A
    rw [GuardArmWalk.asSum,← Finset.sum_boole]
    simp [WordCover.bit]
  rwa [a] at w

def passes (D i g x X : ℕ) :=
  (Finset.range (2^(16*g))).filter
    (fun t => Full D i g (x+2^i*t) (X+2^i*t))

theorem dense {D i g x X : ℕ} (p : 0<g) (q : Start D i g x X) :
    1-4/exp (g/2048:ℝ) ≤ ((passes D i g x X).card:ℝ)/2^(16*g) := by
  let n := 16*g
  have incl : Finset.range (2^n) ⊆ passes D i g x X ∪ (miss n i x ∪ miss n i X) := by
    intro t ht
    by_cases a : breach n (run (x+2^i*t) i) n
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ht,a⟩))
    by_cases b : breach n (run (X+2^i*t) i) n
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ht,b⟩))
    exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ht,full p (lifts q t) a b⟩)
  have h := (Finset.card_le_card incl).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left (Finset.card_union_le _ _) _))
  rw [Finset.card_range] at h
  have hr : (2:ℝ)^n ≤ ((passes D i g x X).card:ℝ)+
      (((miss n i x).card:ℝ)+(miss n i X).card) := by exact_mod_cast h
  have e : (g/2048:ℝ)=n/32768 := by unfold n;push_cast;ring
  rw [e,le_div_iff₀ (by positivity),sub_mul,one_mul,div_mul_eq_mul_div,
      sub_le_comm,le_div_iff₀ (exp_pos _)]
  have u := mul_le_mul_of_nonneg_right (sub_le_iff_le_add'.mpr hr) (exp_pos ((n:ℝ)/32768)).le
  exact u.trans (by rw [add_mul];linarith only [scarce n i x,scarce n i X])

theorem price {D i g x X : ℕ} (p : 0<g) (q : Start D i g x X)
    {α : Type*} (A : Finset α) (C : α → Finset ℕ) (L : α → ℕ) (w : α → ℝ)
    (nn : ∀ a∈A, 0≤w a)
    (hit : ∀ t∈passes D i g x X, 1≤∑ a∈A, if t∈C a then w a else 0)
    (sub : ∀ a∈A, C a ⊆ Finset.range (2^(16*g)))
    (ch : ∀ a∈A, LockBudget.Chain (C a) (16*g) (L a)) :
    1-4/exp (g/2048:ℝ) ≤ ∑ a∈A, w a/2^(L a) :=
  (dense p q).trans (LockCover.bound A _ C L w nn hit sub ch)

#print axioms scarce
#print axioms dense
#print axioms price
end
end StripPrice
