-- Lean 4.30-rc2. Actual converging side of each isolated triple.
import GuardRunIsland
import Mathlib.Analysis.PSeries
namespace GuardRunEscape
open GateTest OrbitBirth GuardRunBoundary GuardRunPack PrimitiveRoots WordCover Classical

theorem posPut (k n t : ℕ) : 0<put k n t :=
  Nat.mul_pos (Nat.two_pow_pos _) (by omega)

theorem uniqueAny {k r s w x z y} (a : Code k r w x z) (b : Code k s w y z) : x=y := by
  induction a generalizing s y with
  | stop =>
    generalize g : (0:ℕ)=c at b
    cases b with
    | stop => rfl
    | step => exact False.elim (Nat.ne_of_gt (posPut _ _ _) g.symm)
  | @step r h j q v z w e p ih =>
    generalize g : put k h (put k j w)=c at b
    cases b with
    | stop => exact False.elim (Nat.ne_of_gt (posPut _ _ _) g)
    | step f l =>
      obtain ⟨rfl,u⟩ := inject g
      obtain ⟨rfl,rfl⟩ := inject u
      rw [ih l] at e
      have := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0<3)) (e.symm.trans f)
      rw [this]

noncomputable def good (t : ℕ) := if Converges t then t else 2*t+1

theorem live {t} (p : Island t) : Converges (good t) := by
  unfold good
  split
  · assumption
  · exact Classical.byContradiction fun b => p.2 (iff_of_false (by assumption) b)

theorem inj {N x y : ℕ} (a : N≤x) (b : x<2*N) (c : N≤y) (d : y<2*N)
    (e : good x=good y) : x=y := by
  unfold good at e
  split at e <;> split at e <;> omega

def Expensive (k B t : ℕ) := ∀ r i, Path r (good t) 1 i → B<bits k r i

theorem actual {k B t : ℕ} (p : Island t) (e : Expensive k B t) :
    ∃ i, (∀ j, CrossScale.run (good t) j=1 → i≤j) ∧
      (∃ r, Path r (good t) 1 i) ∧ ∀ r, Path r (good t) 1 i → B<bits k r i := by
  obtain ⟨i,u,v⟩ := FloorUnion.least (live p)
  have g := complete (good t) i
  rw [u] at g
  exact ⟨i,v,⟨_,g⟩,fun r => e r i⟩

theorem charge (P : ℕ → Prop) (k B N : ℕ) (l : ∀ t, P t → N≤t) :
    tally P (2*N) ≤ 2^B + tally (fun t => P t ∧ Expensive k B t) (2*N) := by
  have u : tally (fun t => P t ∧ ¬Expensive k B t) (2*N) ≤ 2^B := by
    apply FloorUnion.cover _ (fun w t => N≤t ∧ ∃ r, Code k r w (good t) 1)
    · rintro t _ ⟨p,g⟩
      unfold Expensive at g
      push Not at g
      obtain ⟨r,i,f,e⟩ := g
      obtain ⟨w,v,c⟩ := encode k f
      exact ⟨w,v.trans_le (Nat.pow_le_pow_right (by decide) e),l t p,r,c⟩
    · rintro w _ x a y b ⟨m,r,c⟩ ⟨n,s,d⟩
      exact inj m a n b (uniqueAny c d)
  apply Nat.le_trans (GuardRunPack.split P (fun t => P t ∧ ¬Expensive k B t) _)
  apply Nat.add_le_add u
  unfold tally
  apply HubVariance.mono
  intro t _
  by_cases p : P t <;> simp [bit,p]

def threshold (h : ℕ) := h-2*(h.log2+1)

theorem fee (h : ℕ) :
    (2:ℝ)^(threshold h)/2^h ≤ (1/2:ℝ)^h+1/(h:ℝ)^2 := by
  by_cases u : h≤2*(h.log2+1)
  · rw [show threshold h=0 by unfold threshold;omega,pow_zero,div_pow,one_pow]
    exact le_add_of_nonneg_right (by positivity)
  apply le_add_of_nonneg_of_le (by positivity)
  have p : 0<h := by omega
  have g : (h:ℝ)≤2^(h.log2+1) := by exact_mod_cast (Nat.lt_log2_self (n:=h)).le
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  apply le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) g 2) (by positivity))
  rw [← pow_mul,← pow_add,show threshold h+(h.log2+1)*2=h by unfold threshold;omega]

open GuardRunIsland

def keep (M : ℕ → ℕ) (Z : ℕ → ℕ → ℕ) (h t : ℕ) :=
  (((2^h≤t ∧ Island t) ∧ free M Z h (2*t-1)) ∧ free M Z h (2*t)) ∧ free M Z h (2*t+1)

noncomputable def hard (M : ℕ → ℕ) (Z : ℕ → ℕ → ℕ) (k h : ℕ) :=
  tally (fun t => keep M Z h t ∧ Expensive k (threshold h) t) (2*2^h)

theorem series (bad : ∃ x, 0<x ∧ ¬Converges x) (M : ℕ → ℕ) (Z : ℕ → ℕ → ℕ)
    (room : ∀ h, M h≤2^(h/4)) (k : ℕ) :
    ¬Summable (fun h : ℕ => (hard M Z k h : ℝ)/2^h) := by
  intro s
  apply GuardRunIsland.deep bad M Z room
  have a := summable_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num)
  have b := Real.summable_one_div_nat_pow.mpr (by decide : 1<(2:ℕ))
  apply Summable.of_nonneg_of_le (fun h => by positivity) _ ((a.add b).add s)
  intro h
  have v : (triple M Z h : ℝ)≤2^(threshold h)+(hard M Z k h : ℝ) := by
    have g : triple M Z h ≤ 2^(threshold h)+hard M Z k h :=
      charge (keep M Z h) k (threshold h) _ (fun _ p => p.1.1.1.1)
    exact_mod_cast g
  apply le_trans (div_le_div_of_nonneg_right v (by positivity))
  rw [add_div]
  exact add_le_add (fee h) le_rfl

theorem peaks (bad : ∃ x, 0<x ∧ ¬Converges x) (M : ℕ → ℕ) (Z : ℕ → ℕ → ℕ)
    (room : ∀ h, M h≤2^(h/4)) (k C H : ℕ) :
    ∃ h≥H, C*2^h<h^2*hard M Z k h := by
  have s := (Real.summable_one_div_nat_pow.mpr (by decide : 1<(2:ℕ))).mul_left (C:ℝ)
  by_contra! no
  apply series bad M Z room k
  apply (summable_nat_add_iff (H+1)).mp
  apply Summable.of_nonneg_of_le (fun i => by positivity) _ ((summable_nat_add_iff (H+1)).mpr s)
  intro i
  let h := i+(H+1)
  change (hard M Z k h:ℝ)/2^h≤(C:ℝ)*(1/(h:ℝ)^2)
  have p : 0<h := by unfold h;omega
  rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),
    mul_comm (hard M Z k h:ℝ)]
  exact_mod_cast no h (by unfold h;omega)

#print axioms actual
#print axioms peaks
end GuardRunEscape
