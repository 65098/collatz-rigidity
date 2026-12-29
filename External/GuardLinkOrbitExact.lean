-- Lean 4.30.0-rc2. Exact uniform separation criterion, before choosing dyadic representatives.
import GuardLinkOrbitGap
namespace GuardLinkOrbitExact
open Classical GuardDualFuture StripPoolPhase GuardLinkTopWindow GuardLinkOrbitReturn GuardLinkOrbitRange
variable {n z b : ℕ}
def Clear (n z b : ℕ) := ∀ p≤b,∀ q≤b,∀ l m : ℕ,
    Close (K n) (2^l*(3^p*z)) (2^m*(3^q*z)) → p=q

theorem trigger {d : ℕ} (h : Returns n d) (z : ℕ) :
    ∃ e : ℕ,Close (K n) (2^0*(3^d*z)) (2^e*(3^0*z)) := by
  obtain ⟨_,e,_,v,w⟩ := h
  refine ⟨e,?_⟩
  simp only [pow_zero,one_mul]
  constructor <;> simp only [←mul_assoc]
  · exact Nat.mul_le_mul_right _ v
  exact Nat.mul_le_mul_right _ w

theorem exactLength (a : 2^128≤n) (p : 0<z) (d : b≤depth n) :
    Clear n z b ↔ b<length n := by
  constructor
  · intro c
    unfold length first
    split
    · rename_i h
      have r := Nat.find_spec h
      have v : b<Nat.find h := by
        by_contra! e
        obtain ⟨m,t⟩ := trigger r z
        exact r.1.ne' (c _ e 0 (Nat.zero_le _) 0 m t)
      omega
    omega
  intro v i I j J l m t
  exact GuardLinkOrbitReturn.self a p (I.trans_lt (v.trans_le (min_le_right _ _)))
    (J.trans_lt (v.trans_le (min_le_right _ _))) t
#print axioms exactLength
end GuardLinkOrbitExact
