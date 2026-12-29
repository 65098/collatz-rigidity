-- Lean 4.30.0-rc2. Fixed lag allowed, both arms stay above the cut.
import IslandPortDigitDet
namespace IslandPortDigitPrice
open IslandPortDigitDet CrossScale Clock24 GuardSourceTower Finset Classical
noncomputable section
def test (j n k m t y : ℕ) := 2^j≤y ∧ run y m=run (y%2^(k+1)) t ∧
    StripLowOdd.high (2^(11*n)) m y ∧ StripLowOdd.high (2^(11*n)) t (y%2^(k+1))
def bucket (j n k m t : ℕ) := (range (2^(j+1))).filter (test j n k m t)
theorem one {j n k m t : ℕ} (e : 8*n≤k+1) (l : k<j) (w : 1≤n)
    (a : m<2^n) (b : t<2^n) :
    (bucket j n k m t).card ≤ 2^(j-k)*(2^n*(2^n*2^(k+1-8*n))) := by
  let D := k+1-8*n
  let X := fun y => y%2^(k+1)
  let B := fun y => y/2^(k+1)
  have sep {y z} (u : y∈bucket j n k m t) (v : z∈bucket j n k m t)
      (i : X y<X z) (s : B y=B z) (o : odds y m=odds z m)
      (p : odds (X y) t=odds (X z) t) (d : X y%2^D=X z%2^D) : False := by
    obtain ⟨_,h,r,_,g⟩ := mem_filter.mp u
    obtain ⟨_,_,q,f,_⟩ := mem_filter.mp v
    let C := 2^(k+1)*B y
    have yy : X y+C=y := Nat.mod_add_div _ _
    have zz : X z+C=z := by unfold C;rw [s];exact Nat.mod_add_div _ _
    have by0 : 1≤B y := (Nat.le_div_iff_mul_le (by positivity)).mpr (by
      rw [one_mul];exact (Nat.pow_le_pow_right (by decide) l).trans h)
    have c : 2^(k+1)≤C := Nat.le_mul_of_pos_right _ by0
    have x : X y<2^(k+1) := Nat.mod_lt _ (by positivity)
    have z0 : X z<2^(k+1) := Nat.mod_lt _ (by positivity)
    have j0 := det (m:=m) (t:=t) (R:=2^(11*n)) (by positivity) i (x.le.trans c)
      (by omega) (by rw [yy];exact r) (by rw [zz];exact q) g (by rw [zz];exact f)
      (by rw [yy,zz];exact o) p
    have m0 : 2^D≤X z-X y := Nat.le_of_dvd (by omega) ((Nat.modEq_iff_dvd' i.le).mp d)
    have u0 := (Nat.mul_le_mul_left _ m0).trans j0
    have v0 : 2*(m+t)≤2^(3*n) := by
      have h0 := Nat.pow_le_pow_right (by decide : 0<2) (show n+2≤3*n by omega)
      rw [pow_add] at h0;omega
    rw [← pow_add,show 11*n+D=3*n+(k+1) by unfold D;omega,pow_add] at u0
    exact (Nat.mul_lt_mul_of_le_of_lt v0 z0 (Nat.two_pow_pos _)).not_ge u0
  rw [← card_range (2^(j-k)),← card_range (2^n),← card_range (2^(k+1-8*n)),← card_product,← card_product,← card_product]
  apply card_le_card_of_injOn (fun y => (B y,odds y m,odds (X y) t,X y%2^D))
  · intro y u
    refine mem_product.mpr ⟨mem_range.mpr ?_,mem_product.mpr
      ⟨mem_range.mpr ((StripLiftRisk.oddLe _ _).trans_lt a),mem_product.mpr
      ⟨mem_range.mpr ((StripLiftRisk.oddLe _ _).trans_lt b),mem_range.mpr (Nat.mod_lt _ (Nat.two_pow_pos _))⟩⟩⟩
    unfold B
    rw [Nat.div_lt_iff_lt_mul (by positivity),← pow_add,show j-k+(k+1)=j+1 by omega]
    exact mem_range.mp (mem_filter.mp u).1
  intro y u z v h
  obtain ⟨s,o,p,d⟩ := (show B y=B z ∧ odds y m=odds z m ∧ odds (X y) t=odds (X z) t ∧
    X y%2^D=X z%2^D by simpa only [Prod.mk.injEq] using h)
  rcases lt_trichotomy (X y) (X z) with i|i|i
  · exact (sep u v i s o p d).elim
  · have r : X y+2^(k+1)*B y=y := Nat.mod_add_div _ _
    rw [i,s] at r
    exact r.symm.trans (Nat.mod_add_div _ _)
  exact (sep v u i s.symm o.symm p.symm d.symm).elim
#print axioms one
end
end IslandPortDigitPrice
