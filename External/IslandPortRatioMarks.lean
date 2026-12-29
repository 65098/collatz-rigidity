-- Lean 4.30.0-rc2. A finite boundary test that also counts dyadic rounding errors.
import IslandPortRatioPhase
namespace IslandPortRatioMarks
open IslandPortRatioWalk IslandPortRatioPhase OrbitTurn GateTest Finset Classical
noncomputable section
def marks (N : ℕ) := (range (32*N)).filter fun t => N≤t ∧ Change t
def dirty (N : ℕ) := (marks N).biUnion fun t =>
  (Icc 1 8).biUnion fun a => Icc (t/a-9) (t/a+9)
theorem size (N : ℕ) : (dirty N).card≤(marks N).card*152 := by
  apply card_biUnion_le.trans
  apply (sum_le_card_nsmul _ _ 152 (fun _ _ => ?_)).trans_eq (smul_eq_mul ..)
  apply card_biUnion_le.trans
  apply (sum_le_card_nsmul _ _ 19 (fun _ _ => ?_)).trans_eq (by decide)
  rw [Nat.card_Icc];omega
theorem mark {N t a x : ℕ} (v : N≤t) (u : t<32*N) (p : Change t)
    (b : 1≤a) (c : a≤8) (h : close (a*x) t) : x∈dirty N := by
  refine mem_biUnion.mpr ⟨t,mem_filter.mpr ⟨mem_range.mpr u,v,p⟩,
    mem_biUnion.mpr ⟨a,mem_Icc.mpr ⟨b,c⟩,mem_Icc.mpr ?_⟩⟩
  have q := Nat.mod_add_div t a
  have r := Nat.mod_lt t b
  have z := Nat.mul_le_mul_right 9 b
  have g : t/a ≤ x+9 := Nat.le_of_mul_le_mul_left (by rw [mul_add];unfold close at h;omega) b
  have e : x≤t/a+9 := by
    by_contra! l
    have := Nat.mul_le_mul_left a (show t/a+9+1≤x by omega)
    rw [mul_add,mul_add,mul_one] at this
    unfold close at h;omega
  omega

theorem localStep {N x y : ℕ} (p : 2≤N) (l : N≤x) (u : x<4*N)
    (c : x∉dirty N) (e : Link x y) : Converges x ↔ Converges y := by
  by_contra no
  obtain ⟨t,b,a,g,h⟩ := OrbitTurn.one (N:=x) (by omega) (by omega : x<2*x) ⟨le_rfl,y,e,no⟩
  rcases h with h|h
  · exact c (mark (a:=2) (by omega) (by omega) g (by decide) (by decide) (by unfold close;omega))
  exact c (mark (a:=3) (by omega) (by omega) g (by decide) (by decide) (by unfold close;omega))

theorem endStep {N x y : ℕ} (l : N≤x) (u : x<4*N) (r : N≤y) (s : y≤2*N)
    (c : x∉dirty N) (e : align x y) : Converges x ↔ Converges y := by
  obtain ⟨a,b,v,w,g⟩ := e
  have z : 1≤2^a := Nat.two_pow_pos _
  have t : 1≤2^b := Nat.two_pow_pos _
  have i : N≤2^a*x := l.trans (Nat.le_mul_of_pos_left _ z)
  have j : N≤2^b*y := r.trans (Nat.le_mul_of_pos_left _ t)
  have m : 2^a*x≤32*N := (Nat.mul_le_mul v u.le).trans_eq (by ring)
  have n : 2^b*y≤32*N := (Nat.mul_le_mul w s).trans (by omega)
  rw [← OrbitAnchor.shift x a,← OrbitAnchor.shift y b]
  by_contra ne
  unfold close at g
  rcases le_total (2^a*x) (2^b*y) with h|h
  · obtain ⟨k,f,d,o⟩ := crossing h ne
    exact c (mark (by omega) (by omega) o z v (by unfold close;omega))
  obtain ⟨k,f,d,o⟩ := crossing h (fun p => ne p.symm)
  exact c (mark (by omega) (by omega) o z v (by unfold close;omega))

theorem vertical {N x : ℕ} (pos : 0<N) (l : N≤x/2) (u : x/2≤2*N)
    (c : x/2∉dirty N) : Converges x ↔ Converges (x/2) := by
  have g := OrbitAnchor.shift (x/2) 1
  change Converges (2*(x/2)) ↔ _ at g
  rw [← g]
  by_contra ne
  have := Nat.mod_add_div x 2
  have w := Nat.mod_lt x (by decide : 0<2)
  obtain ⟨t,a,b,h⟩ := crossing (by omega : 2*(x/2)≤x) (fun p => ne p.symm)
  exact c (mark (a:=2) (by omega) (by omega) h (by decide) (by decide) (by unfold close;omega))
#print axioms size
#print axioms localStep
#print axioms endStep
#print axioms vertical
end
end IslandPortRatioMarks
