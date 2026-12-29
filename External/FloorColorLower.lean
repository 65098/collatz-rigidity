import HarmonicLower
import HarmonicThin
import FloorColorHarmonic
import Q3ShellOdd
import WordCover

/-! A uniform harmonic lower bound for arbitrary covers of the nonconvergent color.
The selected seed need not run injectively and may lead into a cycle. -/
namespace FloorColorLower
open Finset FloorColor HarmonicLower Clock24 Q1Retention GateTest CrossScale Filter UnitUniform
variable {z x m k u : ℕ} {P : ℕ → Prop}

theorem forest_bad (o : z%2=1) (d : ∀ j : ℕ, S^[j] z ≠ 1)
    (e : x ∈ forest z m) : ¬ Converges x := by
  intro h
  obtain ⟨j,_,v⟩ := mem_biUnion.mp e
  obtain ⟨t,_,g,_⟩ := Q3ShellOdd.lift x (members e).1 j
  rw [(mem_filter.mp v).2.2] at g
  have r := (WordCover.reach x t).mp h
  rw [g] at r
  obtain ⟨i,l⟩ := r
  have b := Q3ShellOdd.project z i
  rw [l,od _ o,od 1 (by decide)] at b
  exact d _ b.symm

theorem raise_bad (o : x%2=1) (d : ¬Converges x) : ¬Converges (4*x+1) := by
  have e : run (4*x+1) 3 = run x 1 := by
    change T (T (T (4*x+1))) = T x
    have e : T (4*x+1) = 4*T x := by unfold T;split_ifs <;> omega
    rw [e]
    have g : T (4*T x) = 2*T x := by unfold T;split_ifs <;> omega
    rw [g]
    exact (show ∀ y, T (2*y) = y by intro y; unfold T;split <;> omega) _
  intro q
  have h := (WordCover.reach _ 3).mp q
  rw [e] at h
  exact d ((WordCover.reach _ 1).mpr h)

theorem transform {A : Finset ℕ} (h : ∀ x ∈ A, x%2=1) :
    (∑ x ∈ A, (1:ℝ)/x) ≤ 5*∑ y ∈ A.image (fun x => (4*x+1:ℕ)), (1:ℝ)/y := by
  rw [sum_image (by intro a _ b _ e;dsimp at e;omega),mul_sum]
  apply sum_le_sum
  intro x hx
  have p : 1 ≤ (x:ℝ) := by exact_mod_cast (show 1 ≤ x by have := h x hx;omega)
  push_cast
  have b : 0 < (x:ℝ) := by linarith
  field_simp
  linarith

theorem upper (o : z%2=1) (d : ∀ j : ℕ, S^[j] z ≠ 1)
    (a : 3≤k) (l : k≤m) (q : ∀ x, 0<x → ¬Converges x → P x) (u : ℕ) :
    (∑ x ∈ forest z m, (1:ℝ)/x) ≤ 2^k + 6*(88*(m:ℝ)+25)*(2*RecordAntichain.C)*
      (mass P k u+1000*(999/1000:ℝ)^u) := by
  let B := (forest z m).filter fun x => ¬ x < 2^k
  let F := B.filter fun x => x%3 ≠ 0
  let D := B.filter fun x => ¬ x%3 ≠ 0
  let G := D.image fun x => (4*x+1:ℕ)
  let h := 11*m+3
  let R := ((8:ℝ)*h+1)*(2*RecordAntichain.C)*(mass P k u+1000*(999/1000:ℝ)^u)
  have test {A : Finset ℕ}
      (e : ∀ x ∈ A, 2^k ≤ x ∧ x<2^(h+1) ∧ x%2=1 ∧ x%3≠0 ∧ ¬ Converges x) :
      (∑ x ∈ A, (1:ℝ)/x) ≤ R := by
    apply FloorColor.harmonic a (by unfold h;omega)
    intro x hx
    obtain ⟨r,s,t,v,w⟩ := e x hx
    exact ⟨r,s,t,v,fun i _ => q _ (GateTest.pos x i ((Nat.two_pow_pos _).trans_le r))
      (fun b => w ((WordCover.reach x i).mpr b))⟩
  have L : (∑ x ∈ F, (1:ℝ)/x) ≤ R := by
    apply test
    intro x hx
    obtain ⟨b,c⟩ := mem_filter.mp hx
    obtain ⟨r,s⟩ := mem_filter.mp b
    exact ⟨le_of_not_gt s,(members r).2.trans_le (Nat.pow_le_pow_right (by decide) (by unfold h;omega)),
      (members r).1,c,forest_bad o d r⟩
  have U : (∑ x ∈ G, (1:ℝ)/x) ≤ R := by
    apply test
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨b,c⟩ := mem_filter.mp hx
    obtain ⟨r,s⟩ := mem_filter.mp b
    obtain ⟨i,j⟩ := members r
    have g : 2^(h+1) = 2^(11*m)*16 := by unfold h;rw [Nat.add_assoc,pow_add];rfl
    exact ⟨by omega,by omega,by omega,by omega,raise_bad i (forest_bad o d r)⟩
  have V := (transform (A:=D) (fun x hx => (members
    (mem_filter.mp (mem_filter.mp hx).1).1).1)).trans (mul_le_mul_of_nonneg_left U (by norm_num))
  have small : (∑ x ∈ (forest z m).filter (fun x => x<2^k), (1:ℝ)/x) ≤ 2^k := by
    apply le_trans (b:=∑ _x ∈ range (2^k), (1:ℝ))
    · apply le_trans _ (sum_le_sum_of_subset_of_nonneg
        (show (forest z m).filter (fun x => x<2^k) ⊆ range (2^k) from
          fun x hx => mem_range.mpr (mem_filter.mp hx).2) (fun _ _ _ => by norm_num))
      apply sum_le_sum
      intro x hx
      have v := (members (mem_filter.mp hx).1).1
      exact one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1)
        (by exact_mod_cast (show 1≤x by omega)) |>.trans (by norm_num)
    simp
  rw [←sum_filter_add_sum_filter_not (forest z m) (fun x => x<2^k)]
  apply le_trans (add_le_add small (show (∑ x ∈ B, (1:ℝ)/x) ≤ R+5*R by
    rw [←sum_filter_add_sum_filter_not B (fun x => x%3 ≠ 0)]
    exact add_le_add L V))
  unfold R h
  push_cast
  exact le_of_eq (by ring)

theorem lower (o : z%2=1) (v : ¬3∣z) (d : ∀ j : ℕ, S^[j] z ≠ 1)
    (p : ∀ j : ℕ, 0<j → S^[j] z ≠ z) (a : 3≤k) (q : ∀ x, 0<x → ¬Converges x → P x) :
    eta/(2112*RecordAntichain.C*z) ≤ mass P k u+1000*(999/1000:ℝ)^u := by
  let M := mass P k u+1000*(999/1000:ℝ)^u
  let C := RecordAntichain.C
  have c : 0<C := RecordAntichain.C_pos
  have r : 0 < (z:ℝ) := by exact_mod_cast (show 0<z by omega)
  have e : eta/(2*(z:ℝ)) ≤ 1056*C*M := by
    by_contra! w
    have b := sub_pos.mpr w
    obtain ⟨N,h⟩ := exists_nat_gt (((2:ℝ)^k+300*C*M)/(eta/(2*(z:ℝ))-1056*C*M))
    obtain ⟨m,i,j,l⟩ := ((eventually_mass o v p).and
      ((eventually_ge_atTop k).and (eventually_ge_atTop N))).exists
    have f := (div_lt_iff₀ b).mp (h.trans_le (Nat.cast_le.mpr l))
    have s : (m:ℝ)*(eta/(2*z)) ≤ 2^k+6*(88*m+25)*(2*C)*M := by
      rw [←mul_div_assoc]
      exact i.trans (upper o d a j q u)
    linarith only [s,f]
  change eta/(2112*C*z) ≤ M
  rw [div_le_iff₀ (by positivity)]
  rw [div_le_iff₀ (by positivity)] at e
  linarith only [e]

theorem pressure (h : ¬ ∀ x, 0<x → Converges x) :
    ∃ z : ℕ, z%2=1 ∧ ¬3∣z ∧ ¬Converges z ∧
      ∀ P : ℕ → Prop, (∀ x, 0<x → ¬Converges x → P x) → ∀ k ≥ 3, ∀ u : ℕ,
      eta/(2112*RecordAntichain.C*z) ≤ mass P k u+1000*(999/1000:ℝ)^u := by
  obtain ⟨z,o,v,d,p⟩ := HarmonicThin.extract h
  refine ⟨z,o,v,?_,fun _ q _ a _ => lower o v d p a q⟩
  rintro ⟨i,l⟩
  have b := Q3ShellOdd.project z i
  rw [l,od _ o,od 1 (by decide)] at b
  exact d _ b.symm

#print axioms forest_bad
#print axioms raise_bad
#print axioms upper
#print axioms lower
#print axioms pressure
end FloorColorLower
