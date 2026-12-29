-- Lean 4.30.0-rc2. No multiplicative gain for a whole interval of adjacent depths.
import StripMany
namespace StripManyMass
open StripExtensions StripMany StripNoise Clock24 CrossScale Classical Real
noncomputable section

def deviations (n i x : ℕ) :=
  (Finset.range (2^n)).filter (fun t => deviant n (run (x+2^i*t) i) n)

theorem scarce (n i x : ℕ) :
    ((deviations n i x).card:ℝ)*((n:ℝ)+1)^6 ≤ 2*2^n := by
  let A := (Finset.range (2^n)).filter (fun r => deviant n (0+r) n)
  have l : (deviations n i x).card≤A.card := by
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
  apply (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr l) (by positivity)).trans
  have w := StripNoise.chunk n 0 0
  simp only [event,Nat.sub_zero] at w
  have a : (PrimitiveRoots.tally (fun j => deviant n (0+j) n) (2^n):ℝ) = A.card := by
    unfold A
    rw [GuardArmWalk.asSum,← Finset.sum_boole]
    simp [WordCover.bit]
  rwa [a] at w


def rows (D i g n J x X : ℕ) :=
  (Finset.range (2^n)).filter (fun t => Suite D i g n J (x+2^i*t) (X+2^i*t))

theorem dense {D i g x X n J : ℕ} (q : Start D i g x X)
    (z : 32*radius n≤g) (w : 6*J+17*g≤n) :
    1-4/((n:ℝ)+1)^6 ≤ ((rows D i g n J x X).card:ℝ)/2^(n) := by
  have incl : Finset.range (2^n) ⊆ rows D i g n J x X ∪ (deviations n i x ∪ deviations n i X) := by
    intro t ht
    by_cases a : deviant n (run (x+2^i*t) i) n
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ht,a⟩))
    by_cases b : deviant n (run (X+2^i*t) i) n
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ht,b⟩))
    exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ht,many (lifts q t) z w a b⟩)
  have h := (Finset.card_le_card incl).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left (Finset.card_union_le _ _) _))
  rw [Finset.card_range] at h
  have hr : (2:ℝ)^n ≤ ((rows D i g n J x X).card:ℝ)+
      (((deviations n i x).card:ℝ)+(deviations n i X).card) := by exact_mod_cast h
  rw [le_div_iff₀ (by positivity),sub_mul,one_mul,div_mul_eq_mul_div,
      sub_le_comm,le_div_iff₀ (by positivity)]
  have u := mul_le_mul_of_nonneg_right (sub_le_iff_le_add'.mpr hr) (by positivity : (0:ℝ) ≤ ((n:ℝ)+1)^6)
  exact u.trans (by rw [add_mul];linarith only [scarce n i x,scarce n i X])


theorem price {D i g x X n J : ℕ} (q : Start D i g x X)
    (z : 32*radius n≤g) (w : 6*J+17*g≤n)
    {α : Type*} (A : Finset α) (C : α → Finset ℕ) (L : α → ℕ) (wt : α → ℝ)
    (nn : ∀ a∈A, 0≤wt a)
    (hit : ∀ t∈rows D i g n J x X, 1≤∑ a∈A, if t∈C a then wt a else 0)
    (sub : ∀ a∈A, C a ⊆ Finset.range (2^n))
    (ch : ∀ a∈A, LockBudget.Chain (C a) n (L a)) :
    1-4/((n:ℝ)+1)^6 ≤ ∑ a∈A, wt a/2^(L a) :=
  (dense q z w).trans (LockCover.bound A _ C L wt nn hit sub ch)
#print axioms dense
#print axioms price
end
end StripManyMass
