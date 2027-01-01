import PrivateAffine
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range

namespace Q2Audit
def hits (M q c a : ℕ) : Finset ℕ :=
  (Finset.range M).filter fun k => q ∣ c + a*k

theorem hitsBound (M q c a : ℕ) (cop : q.Coprime a) :
    (hits M q c a).card ≤ M / q + 1 := by
  have hf : Set.MapsTo (fun k : ℕ => k/q) (↑(hits M q c a))
      (↑(Finset.range (M/q+1))) := by
    intro k hk
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le
      (Nat.div_le_div_right (Finset.mem_range.mp (Finset.mem_filter.mp hk).1).le))
  have inj : Set.InjOn (fun k : ℕ => k/q) (↑(hits M q c a)) := by
    intro k hk l hl eq
    have h := (Nat.modEq_zero_iff_dvd.mpr (Finset.mem_filter.mp hk).2).trans
      (Nat.modEq_zero_iff_dvd.mpr (Finset.mem_filter.mp hl).2).symm
    have he : k%q = l%q := Nat.ModEq.cancel_left_of_coprime cop
      (Nat.ModEq.add_left_cancel (Nat.ModEq.refl c) h)
    change k/q = l/q at eq
    calc
      _ = k%q + q*(k/q) := (Nat.mod_add_div k q).symm
      _ = l%q + q*(l/q) := by rw [he,eq]
      _ = _ := Nat.mod_add_div l q
  simpa only [Finset.card_range] using Finset.card_le_card_of_injOn _ hf inj

theorem primePower (M c E h p : ℕ) (pr : p.Prime) (hp : 2 < p) :
    (hits M (p^h) c (2^E)).card ≤ M/(p^h)+1 := by
  apply hitsBound
  exact ((pr.coprime_iff_not_dvd.mpr
    (fun d => (Nat.not_le_of_lt hp) (Nat.le_of_dvd (by decide) d))).pow_right E).pow_left h

theorem gridPower (M c E r h p : ℕ) (pr : p.Prime) (hp : 3 < p) :
    (hits M (p^h) c (2^E*3^r)).card ≤ M/(p^h)+1 := by
  apply hitsBound
  have h2 : p.Coprime 2 := pr.coprime_iff_not_dvd.mpr
    (fun d => (Nat.not_le_of_lt (show 2 < p by omega)) (Nat.le_of_dvd (by decide) d))
  have h3 : p.Coprime 3 := pr.coprime_iff_not_dvd.mpr
    (fun d => (Nat.not_le_of_lt hp) (Nat.le_of_dvd (by decide) d))
  exact ((h2.pow_right E).mul_right (h3.pow_right r)).pow_left h

theorem affineOrders {α : Type*} {x r E q v : α → ℕ} {t : α → ℝ}
    {P D : ℕ} {y L U : ℝ}
    (aff : ∀ a, (3:ℝ)^r a * x a = 2^E a * (y-t a))
    (scale : ∀ a, (2:ℝ)^E a ≤ L * 3^r a)
    (span : ∀ a b, r a ≤ r b + D)
    (lo : ∀ a, 0 ≤ t a) (hi : ∀ a, t a ≤ U)
    (budget : L * 3^D * U < P)
    (fac : ∀ a, x a = q a * 3 ^ v a)
    (odd : ∀ a, ¬ 2 ∣ x a) (unit : ∀ a, ¬ 3 ∣ q a)
    (big : ∀ a, ∃ p : ℕ, p.Prime ∧ 3 < p ∧ P ≤ p ∧ p ∣ x a)
    (s t' : Multiset α) :
    (s.map x).prod = (t'.map x).prod ↔
    s.map q = t'.map q ∧ (s.map v).sum = (t'.map v).sum :=
  gapOrders fac odd unit (affineGap aff scale span lo hi budget) big s t'
end Q2Audit
#print axioms Q2Audit.primePower
#print axioms Q2Audit.gridPower
#print axioms Q2Audit.affineOrders
