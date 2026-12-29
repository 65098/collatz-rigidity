-- Lean 4.30.0-rc2. Dyadic spacing of two roots admitting a short lifted meeting.
import StripLate
import Mathlib.NumberTheory.Multiplicity
namespace StripPadic

theorem square {k t d : ℕ} (p : 0<t) (q : 0<d)
    (e : t ≡ 3^d*t [MOD 2^k]) : 2^k≤8*d*t := by
  have v := e.trans (e.mul_left (3^d))
  rw [← mul_assoc,← pow_add] at v
  have c : 1<3^(d+d) := Nat.one_lt_pow (by omega) (by decide)
  have w := (Nat.modEq_iff_dvd' (Nat.le_mul_of_pos_left t (by omega : 0<3^(d+d)))).mp v
  rw [show 3^(d+d)*t-t=(3^(d+d)-1)*t by rw [Nat.sub_mul,one_mul]] at w
  have l := (padicValNat_dvd_iff_le
    (by exact Nat.ne_of_gt (Nat.mul_pos (show 0<3^(d+d)-1 by omega) p))).mp w
  rw [padicValNat.mul (by omega) p.ne'] at l
  have z := padicValNat.pow_two_sub_one (by decide : 1<3) (by decide)
    (by omega : d+d≠0) (show Even (d+d) from ⟨d,rfl⟩)
  rw [show 3+1=2^2 by decide,show 3-1=2 by decide,padicValNat.prime_pow,
    padicValNat.self (by decide),← two_mul,padicValNat.mul (by decide) q.ne',
    padicValNat.self (by decide)] at z
  rw [← two_mul] at l
  have k1 : k≤3+padicValNat 2 d+padicValNat 2 t := by omega
  apply (Nat.pow_le_pow_right (by decide : 0<2) k1).trans
  rw [pow_add,pow_add]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left 8 (Nat.le_of_dvd q pow_padicValNat_dvd))
    (Nat.le_of_dvd p pow_padicValNat_dvd)

theorem uneven {k t A B : ℕ} (p : 0<t) (o : A%2≠B%2)
    (e : A*t ≡ B*t [MOD 2^k]) : 2^k≤t := by
  have f {a b : ℕ} (l : a≤b) (s : a%2≠b%2) (h : a*t ≡ b*t [MOD 2^k]) : 2^k≤t := by
    have q := (Nat.modEq_iff_dvd' (Nat.mul_le_mul_right t l)).mp h
    rw [← Nat.sub_mul] at q
    have c : Nat.Coprime (2^k) (b-a) := (Nat.coprime_two_left.mpr
      (show Odd (b-a) from ⟨(b-a)/2,by omega⟩)).pow_left _
    exact Nat.le_of_dvd p (c.dvd_of_dvd_mul_left q)
  rcases le_total A B with l|l
  · exact f l o e
  exact f l (Ne.symm o) e.symm

theorem spaced {k t a b i j : ℕ} (p : 0<t) (u : a≤ i) (v : b≤j)
    (n : i≠j ∨ a≠b)
    (w : 3^a*(2^(max i j-i)*t) ≡ 3^b*(2^(max i j-j)*t) [MOD 2^k]) :
    2^k≤8*(max i j+1)*t := by
  have l {a b : ℕ} (q : a<b) (e : 3^a*t ≡ 3^b*t [MOD 2^k]) : 2^k≤8*(b-a)*t := by
    have c : Nat.Coprime (2^k) (3^a) := ((by decide : Nat.Coprime 2 3).pow_left _).pow_right _
    have y : 3^a*t ≡ 3^a*(3^(b-a)*t) [MOD 2^k] := by
      rw [← mul_assoc,← pow_add,Nat.add_sub_of_le q.le];exact e
    exact square p (by omega) (Nat.ModEq.cancel_left_of_coprime c y)
  by_cases h : i=j
  · subst j
    simp only [max_self,Nat.sub_self,pow_zero,one_mul] at w ⊢
    rcases lt_or_gt_of_ne (n.resolve_left (by simp)) with c|c
    · exact (l c w).trans (Nat.mul_le_mul_right _ (by omega))
    exact (l c w.symm).trans (Nat.mul_le_mul_right _ (by omega))
  rw [← mul_assoc,← mul_assoc] at w
  apply le_trans _ (Nat.le_mul_of_pos_left t (by positivity : 0<8*(max i j+1)))
  refine uneven p ?_ w
  have odd (m : ℕ) : 3^m%2=1 := by rw [Nat.pow_mod];simp
  have ev (m d : ℕ) (s : 0<d) : 3^m*2^d%2=0 :=
    Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right (dvd_pow_self _ s.ne') _)
  rcases lt_or_gt_of_ne h with r|r
  · rw [max_eq_right r.le,Nat.sub_self,pow_zero,mul_one,odd,ev _ _ (by omega)];decide
  rw [max_eq_left r.le,Nat.sub_self,pow_zero,mul_one,odd,ev _ _ (by omega)];decide
#print axioms spaced
end StripPadic
