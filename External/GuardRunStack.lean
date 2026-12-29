-- Lean 4.30-rc2. All coding parameters on a common set.
import GuardRunEscape
namespace GuardRunStack
open GuardRunEscape GuardRunBoundary GuardRunPack PrimitiveRoots WordCover Classical

def cut (h : ℕ) := h-4*(h.log2+1)
def Strong (h t : ℕ) := ∀ k, Expensive k (cut h) t

theorem allK {h t : ℕ} (g : ∀ k<h+1, Expensive k (cut h) t) : Strong h t := by
  intro k r i p
  by_cases u : k<h+1
  · exact g k u r i p
  by_cases e : r=0
  · subst r
    have zero {x y i} (w : Path 0 x y i) : i=0 := by cases w;rfl
    have a := g 0 (Nat.succ_pos _) 0 i p
    rw [zero p] at a ⊢;simp [bits] at a
  have v := Nat.le_mul_of_pos_right (2*(k+1)) (by omega : 0<r)
  exact Nat.lt_of_le_of_lt (Nat.sub_le h _) (Nat.lt_of_lt_of_le (by omega : h<2*(k+1))
    (v.trans (Nat.le_add_left _ _)))

theorem cost (h : ℕ) (P : ℕ → Prop) (p : ∀ t, P t → 2^h≤t) (m : ℕ) :
    tally P (2*2^h) ≤ m*2^(cut h)+
      tally (fun t => P t ∧ ∀ k<m, Expensive k (cut h) t) (2*2^h) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have a := charge (fun t => P t ∧ ∀ k<m, Expensive k (cut h) t) m (cut h) _
      (fun t g => p t g.1)
    have b : (fun t => (P t ∧ ∀ k<m, Expensive k (cut h) t) ∧ Expensive m (cut h) t) =
        (fun t => P t ∧ ∀ k<m+1, Expensive k (cut h) t) := by
      funext t;apply propext
      constructor
      · rintro ⟨⟨l,v⟩,w⟩
        exact ⟨l,fun k u => by by_cases z : k=m; · exact z.symm ▸ w
                               exact v k (by omega)⟩
      · rintro ⟨l,v⟩
        exact ⟨⟨l,fun k u => v k (by omega)⟩,v m (by omega)⟩
    rw [b] at a
    rw [Nat.succ_mul m];omega

theorem budget (h : ℕ) (P : ℕ → Prop) (p : ∀ t, P t → 2^h≤t) :
    tally P (2*2^h) ≤ (h+1)*2^(cut h)+
      tally (fun t => P t ∧ Strong h t) (2*2^h) := by
  have w : (fun t => P t ∧ Strong h t) =
      (fun t => P t ∧ ∀ k<h+1, Expensive k (cut h) t) := by
    funext t; exact propext (and_congr_right fun _ => ⟨fun u k _ => u k,allK⟩)
  rw [w];exact cost h P p _

theorem pay (h : ℕ) (l : 128≤h) :
    ((h:ℝ)+1)*2^(cut h)/2^h ≤ 1/(h:ℝ)^2 := by
  have m : 7≤h.log2 := (Nat.le_log2 (by omega : h≠0)).mpr l
  have u (n : ℕ) (e : 7≤n) : 4*(n+1)≤2^n := by
    induction n, e using Nat.le_induction with
    | base => decide
    | succ n _ ih => rw [Nat.pow_succ];omega
  have f := (u _ m).trans ((Nat.le_log2 (by omega : h≠0)).mp (Nat.le_refl _))
  have g : (h:ℝ)+1≤2^(h.log2+1) := by exact_mod_cast (Nat.lt_log2_self (n:=h))
  have y : (h:ℝ)^2≤(2^(h.log2+1):ℝ)^2 := pow_le_pow_left₀ (by positivity) (by linarith) _
  have z : (2:ℝ)^(h.log2+1)≥1 := one_le_pow₀ (by norm_num)
  have w : 0<h := by omega
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  calc
    _ ≤ (2^(h.log2+1):ℝ)*2^(cut h)*(2^(h.log2+1))^2 :=
      mul_le_mul (mul_le_mul_of_nonneg_right g (by positivity)) y (by positivity) (by positivity)
    _ ≤ (2^(h.log2+1):ℝ)*2^(cut h)*(2^(h.log2+1))^2*2^(h.log2+1) :=
      le_mul_of_one_le_right (by positivity) z
    _ = _ := by
      rw [← pow_mul,← pow_add,← pow_add,← pow_add]
      congr 1
      unfold cut;omega

noncomputable def rate (P : ℕ → ℕ → Prop) (h : ℕ) : ℝ :=
  (tally (P h) (2*2^h) : ℝ)/2^h

theorem transfer (P : ℕ → ℕ → Prop) (p : ∀ h t, P h t → 2^h≤t)
    (d : ¬Summable (rate P)) :
    ¬Summable (rate (fun h t => P h t ∧ Strong h t)) := by
  intro s
  apply d
  have a := Real.summable_one_div_nat_pow.mpr (by decide : 1<(2:ℕ))
  apply (summable_nat_add_iff 128).mp
  apply Summable.of_nonneg_of_le (fun i => by unfold rate;positivity) _
    ((summable_nat_add_iff 128).mpr (a.add s))
  intro i
  let h := i+128
  have u : (tally (P h) (2*2^h) : ℝ)≤((h:ℝ)+1)*2^(cut h)+
      (tally (fun t => P h t ∧ Strong h t) (2*2^h) : ℝ) := by
    exact_mod_cast budget h (P h) (p h)
  apply le_trans (div_le_div_of_nonneg_right u (by positivity))
  rw [add_div]
  exact add_le_add (pay _ (by unfold h;omega)) le_rfl

#print axioms transfer
end GuardRunStack
