-- Lean 4.30.0-rc2. Dyadic ancestors here are source prefixes, not orbit ancestors.
import GuardSourceGroup
namespace GuardSourceTower
open LockGoal Filter Classical GateTest
noncomputable section

def visits (S : ℕ → Finset ℕ) (h x : ℕ) :=
  (Finset.range h).filter fun i => x%2^(i+1) ∈ S i
def low (S : ℕ → Finset ℕ) (k h : ℕ) :=
  (S h).filter fun x => (visits S h x).card ≤ k
def high (S : ℕ → Finset ℕ) (k h : ℕ) :=
  (S h).filter fun x => k < (visits S h x).card
def mass (S : ℕ → Finset ℕ) (h : ℕ) := ((S h).card:ℝ)/2^(h+1)

theorem lift {S : Finset ℕ} {m H : ℕ} (u : S⊆Finset.range (2^m)) (p : m≤H) :
    S.card * 2^(H-m) ≤ ((Finset.range (2^H)).filter fun x => x%2^m∈S).card := by
  rw [← Finset.card_range (2^(H-m)),← Finset.card_product]
  let f := fun z : ℕ × ℕ => z.1+2^m*z.2
  have rem (z) (a : z∈S ×ˢ Finset.range (2^(H-m))) : f z%2^m=z.1 := by
    simp [f,Nat.mod_eq_of_lt (Finset.mem_range.mp (u (Finset.mem_product.mp a).1))]
  apply Finset.card_le_card_of_injOn f
  · intro z a
    obtain ⟨l,r⟩ := Finset.mem_product.mp a
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_,by rwa [rem z a]⟩
    have q := Nat.mul_le_mul_left (2^m) (Finset.mem_range.mp r)
    rw [Nat.mul_succ,← pow_add,Nat.add_sub_of_le p] at q
    have := Finset.mem_range.mp (u l)
    unfold f;omega
  intro z a w b e
  have d := (rem z a).symm.trans ((congrArg (·%2^m) e).trans (rem w b))
  unfold f at e
  rw [d] at e
  exact Prod.ext d (Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) (Nat.add_left_cancel e))

theorem cap (S : ℕ → Finset ℕ) (k H x : ℕ) :
    (visits (low S k) H x).card ≤ k+1 := by
  let V := visits (low S k) H x
  by_cases z : V.Nonempty
  · let j := V.max' z
    have p := (Finset.mem_filter.mp (Finset.mem_filter.mp (V.max'_mem z)).2).2
    have sub : V ⊆ insert j (visits S j (x%2^(j+1))) := by
      intro i a
      have q : i≤j := V.le_max' i a
      rcases q.eq_or_lt with e|l
      · exact Finset.mem_insert.mpr (.inl e)
      apply Finset.mem_insert.mpr;right
      apply Finset.mem_filter.mpr
      rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (Nat.succ_le_succ l.le))]
      exact ⟨Finset.mem_range.mpr l,(Finset.mem_filter.mp (Finset.mem_filter.mp a).2).1⟩
    exact (Finset.card_le_card sub).trans ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ p))
  change V.card ≤ _
  simp [Finset.not_nonempty_iff_eq_empty.mp z]

theorem paid {S : ℕ → Finset ℕ} (u : ∀ h, S h⊆Finset.range (2^(h+1))) (k : ℕ) :
    Summable (mass (low S k)) := by
  apply summable_of_sum_range_le (c:=((k+1:ℕ):ℝ)) (fun i => by unfold mass;positivity)
  intro H
  let A := Finset.range (2^H)
  have b (i) (a : i∈Finset.range H) :
      mass (low S k) i * 2^H ≤ ∑ x∈A, if x%2^(i+1)∈low S k i then (1:ℝ) else 0 := by
    have p : i+1≤H := Finset.mem_range.mp a
    have w := lift (S:=low S k i) ((Finset.filter_subset _ _).trans (u i)) p
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
    unfold mass
    rw [div_mul_eq_mul_div,mul_div_assoc,← show (2:ℝ)^(H-(i+1))=2^H/2^(i+1) by
        rw [eq_div_iff (by positivity),← pow_add,Nat.sub_add_cancel p]]
    exact_mod_cast w
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ)<2^H)
  rw [Finset.sum_mul]
  apply (Finset.sum_le_sum b).trans
  rw [Finset.sum_comm]
  apply le_trans _ (by simp [A,mul_comm,add_mul] : (∑ _x∈A, ((k+1:ℕ):ℝ))≤_)
  apply Finset.sum_le_sum
  intro x _
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast cap S k H x

theorem forced (bad : ∃ x, 0<x ∧ ¬Converges x) (k : ℕ) :
    ¬ Summable (mass (high core k)) := by
  intro s
  have u (h : ℕ) : core h⊆Finset.range (2^(h+1)) := by
    intro x v
    have := (Finset.mem_filter.mp (Finset.mem_filter.mp v).1).1
    rwa [pow_succ']
  obtain ⟨x,a,n⟩ := bad
  apply n
  apply CollatzGoal.criterion.mpr _ x a
  apply LockGoal.sufficient ((paid u k).add s)
  apply Eventually.of_forall
  intro h
  rw [GuardSourceMenu.optimal]
  unfold mass high low
  rw [← add_div,← Nat.cast_add]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (by
    simpa only [not_le] using (Finset.card_filter_add_card_filter_not
      (s:=core h) (fun x => (visits core h x).card≤k)).symm.le)) (by positivity)

#print axioms paid
#print axioms forced
end
end GuardSourceTower
