import SieveTotal

namespace Q2Audit
open Finset RankAudit RankAudit.Clock
noncomputable section
open scoped Classical

def cutoff (d : ℕ) := 2^(d+2)*3^d*3^d
theorem cut_ge (d : ℕ) : 3 < cutoff d := by
  have a : 2^2 ≤ 2^(d+2) := Nat.pow_le_pow_right (by decide) (by omega)
  have b : 1 ≤ 3^d := Nat.one_le_pow _ _ (by decide)
  unfold cutoff
  exact lt_of_lt_of_le (by decide : 3 < 2^2*1*1) (Nat.mul_le_mul (Nat.mul_le_mul a b) b)

theorem reprRow {x y X Y b d : ℕ} (hy : 2*3^d*3^d < Y) (yy : Y ≤ y)
    (cap : X ≤ Y*2^d) (h : x ∈ tree y X b d) :
    ∃ r E : ℕ, ∃ t : ℝ, r ≤ d ∧ 0 ≤ t ∧ t ≤ 3^d ∧
      (3:ℝ)^r * x = 2^E * (y-t) ∧ (2:ℝ)^E ≤ 2^(d+1)*3^r := by
  obtain ⟨hx,o,r,_,hd,hr⟩ := mem_tree.mp h
  obtain ⟨e,he,hc⟩ := realise x r o
  obtain ⟨l,u⟩ := boundsRun x e
  rw [he,hr,hc] at l u
  have v : 3^r ≤ 3^d := Nat.pow_le_pow_right (by decide) hd
  have y2 : 2*3^r ≤ y := by
    have : 1 ≤ 3^d := Nat.one_le_pow _ _ (by decide)
    nlinarith
  have v2 : 2^e * y ≤ 2*3^r*x := by
    nlinarith [Nat.mul_le_mul_left (2^e) y2,Nat.zero_le (3^r)]
  have n : 2^e ≤ 2^(d+1)*3^r := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < y)
    calc
      _ ≤ _ := v2
      _ ≤ 2*3^r*(y*2^d) := Nat.mul_le_mul_left _ ((hx.trans cap).trans (Nat.mul_le_mul_right _ yy))
      _ = _ := by rw [pow_succ];ring
  refine ⟨r,e,((2:ℝ)^e*y-3^r*x)/2^e,hd,?_,?_,?_,by exact_mod_cast n⟩
  · exact div_nonneg (sub_nonneg.mpr (by exact_mod_cast l)) (by positivity)
  · rw [div_le_iff₀ (by positivity),sub_le_iff_le_add]
    exact_mod_cast (show 2^e*y ≤ 3^d*2^e + 3^r*x by
      nlinarith [Nat.mul_le_mul_right (2^e) v,Nat.zero_le (3^r)])
  · field_simp
    ring

theorem treeGap {y X Y b d : ℕ} (hy : 2*3^d*3^d < Y) (yy : Y ≤ y)
    (cap : X ≤ Y*2^d) :
    Gap (fun a : tree y X b d => a.val) (cutoff d) := by
  choose r e t h using fun a : tree y X b d => reprRow hy yy cap a.property
  refine affineGap (y:=y) (D:=d) (L:=2^(d+1)) (U:=3^d)
    (r:=r) (E:=e) (t:=t) (fun i => (h i).2.2.2.1) (fun i => (h i).2.2.2.2)
    (fun i j => (h i).1.trans (Nat.le_add_left _ _))
    (fun i => (h i).2.1) (fun i => (h i).2.2.1) ?_
  unfold cutoff
  push_cast
  have a : (2:ℝ)^(d+1) < 2^(d+2) := pow_lt_pow_right₀ (by norm_num) (by omega)
  gcongr

theorem gapSep {T : Finset ℕ} {P : ℕ} (pos : Pos T) (odd : ∀ i ∈ T, ¬2 ∣ i)
    (gap : Gap (fun a : T => a.val) P) : Sep P T := by
  intro x hx z hz p _ hp dx dz
  have align (a b : ℕ) (ha : a ∈ T) (hb : b ∈ T) (da : p ∣ a) (db : p ∣ b)
      (i l e : ℕ) (h : Close (3^i*a) (2^e*(3^l*b)) P) : core a = core b := by
    have eq := close_eq h hp.le (dvd_mul_of_dvd_right da _)
      (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right db _) _)
    have fac (n : ℕ) : 3^n.factorization 3 * core n = n :=
      Nat.ordProj_mul_ordCompl_eq_self n 3
    conv_lhs at eq => rw [← fac a,← mul_assoc,← pow_add]
    conv_rhs at eq => rhs; rw [← fac b,← mul_assoc,← pow_add]
    apply odd_core _ (Nat.not_dvd_ordCompl Nat.prime_three (pos a ha).ne')
      (Nat.not_dvd_ordCompl Nat.prime_three (pos b hb).ne') eq
    intro u
    apply odd a ha
    exact (fac a) ▸ dvd_mul_of_dvd_right u _
  obtain ⟨i,l,e,h|h⟩ := gap ⟨x,hx⟩ ⟨z,hz⟩
  · exact align x z hx hz dx dz i l e h
  · exact (align z x hz hx dz dx i l e h).symm

theorem actualSep {y X Y b d : ℕ} (hy : 2*3^d*3^d < Y) (yy : Y ≤ y)
    (cap : X ≤ Y*2^d) : Sep (cutoff d) (tree y X b d) :=
  gapSep (positive _ _ _ _) (fun i h => by have := (mem_tree.mp h).2.1; omega) (treeGap hy yy cap)

end
end Q2Audit
#print axioms Q2Audit.actualSep
