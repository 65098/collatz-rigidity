import PaperEnergyTriple
import PaperTriple
import TreeSidonHeight

/-! Passing from a cover by short depth intervals to ordered energy. -/
namespace PaperEnergy
open Finset PaperTriple
variable {k d w r y X : ℕ}

theorem cover {S : Finset ℕ} (p : Pos S) (l : 0<k) (F : Fin k → ℕ → Prop)
    (h : ∀ i, B3 (F i)) (c : ∀ x ∈ S, ∃ i, F i x) :
    energy3 S ≤ 6*k^3*S.card^3 := by
  classical
  let color : ℕ → Fin k := fun x =>
    if a : x ∈ S then Classical.choose (c x a) else ⟨0,l⟩
  have incl {x : ℕ} {i : Fin k} (a : x ∈ block S color i) : F i x := by
    obtain ⟨b,rfl⟩ := mem_filter.mp a
    simp only [color, dif_pos b]
    exact Classical.choose_spec (c x b)
  apply grouped3 S color p
  intro i
  exact fun a b c d e f => h i (incl a) (incl b) (incl c) (incl d) (incl e) (incl f)

def lower (d w i : ℕ) := min (i*(w+1)) (d-w)

theorem locate (l : w≤d) (u : d < k*(w+1)) (rle : r≤d) :
    ∃ i : Fin k, lower d w i ≤ r ∧ r ≤ lower d w i+w := by
  refine ⟨⟨r/(w+1), (Nat.div_lt_iff_lt_mul (by omega)).mpr (lt_of_le_of_lt rle u)⟩, ?_⟩
  have a := Nat.mod_add_div r (w+1)
  have b := Nat.mod_lt r (show 0 < w+1 by omega)
  rw [mul_comm (w+1)] at a
  simp only [lower]
  omega

theorem via_bands {S : Finset ℕ} (l : w≤d) (u : d < k*(w+1))
    (src : ∀ x ∈ S, TreeSidonHeight.source y d X x)
    (h : ∀ m, m+w ≤ d → B3 (source y m w X)) :
    energy3 S ≤ 6*k^3*S.card^3 := by
  have pos : Pos S := by
    intro x hx
    have := (src x hx).1
    omega
  have kp : 0<k := by
    by_contra! z
    simp [show k=0 by omega] at u
  refine cover pos kp (fun i => source y (lower d w i) w X) ?_ ?_
  · intro i
    apply h
    unfold lower
    omega
  · intro x hx
    obtain ⟨o,v,t,r,j,g⟩ := src x hx
    obtain ⟨i,a,b⟩ := locate l u j
    exact ⟨i,o,v,t,r,a,b,g⟩

theorem bridge {S : Finset ℕ} (l : w≤d) (u : d < k*(w+1))
    (src : ∀ x ∈ S, TreeSidonHeight.source y d X x)
    (p : 6*(3:ℝ)^(3*w)*(3/2:ℝ)^d<y)
    (s : 4*((3/2:ℝ)^d)^2*(2*X*3^w/(y:ℝ))<y)
    (q : ((3/2:ℝ)^d)^3*(2*X*3^w/(y:ℝ))^2<y) :
    energy3 S ≤ 6*k^3*S.card^3 := by
  refine via_bands l u src fun m h => ?_
  have e := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3/2) h
  apply PaperTriple.bound
  · exact (mul_le_mul_of_nonneg_left e (by positivity)).trans_lt p
  · apply lt_of_le_of_lt _ s
    gcongr
  · apply lt_of_le_of_lt _ q
    gcongr

theorem fourteen {S : Finset ℕ} {j : ℕ} (j0 : 216 ≤ j)
    (dl : d = (j-1)/4+2) (wl : w = j/54)
    (src : ∀ x ∈ S, TreeSidonHeight.source y d X x)
    (p : 6*(3:ℝ)^(3*w)*(3/2:ℝ)^d<y)
    (s : 4*((3/2:ℝ)^d)^2*(2*X*3^w/(y:ℝ))<y)
    (q : ((3/2:ℝ)^d)^3*(2*X*3^w/(y:ℝ))^2<y) :
    energy3 S ≤ 6*14^3*S.card^3 :=
  bridge (by omega) (by omega) src p s q

end PaperEnergy
#print axioms PaperEnergy.bridge
#print axioms PaperEnergy.fourteen
