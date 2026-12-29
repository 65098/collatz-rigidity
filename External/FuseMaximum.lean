import FuseReach
namespace FuseMaximum
open Finset Classical FuseState FuseRoot FuseDrift
noncomputable section

theorem pos (w : State) : 0 ≤ V w := by
  obtain ⟨h,c⟩ := w
  exact le_trans (add_nonneg (Nat.cast_nonneg _) (mul_nonneg (pow_pos ap _).le
    (rootPos _))) (bound h c)

theorem box (R : ℝ) : ∃ S : Finset State, ∀ w, V w ≤ R → w ∈ S := by
  obtain ⟨H,g⟩ := exists_nat_gt R
  obtain ⟨D,t⟩ := exists_nat_gt ((R/a^H)^2)
  refine ⟨(range H) ×ˢ (Icc (-(D:ℤ)) D),?_⟩
  rintro ⟨h,c⟩ v
  have b := (bound h c).trans v
  have e := mul_nonneg (pow_pos ap h).le (rootPos c)
  have u : h < H := by exact_mod_cast (show (h:ℝ)<H by linarith)
  have z := pow_le_pow_of_le_one ap.le (show a≤1 by norm_num [a]) u.le
  have r : root c ≤ R/a^H := by
    rw [le_div_iff₀ (pow_pos ap H)]
    linarith only [b,Nat.cast_nonneg (α:=ℝ) h,mul_le_mul_of_nonneg_right z (rootPos c)]
  have i := (pow_le_pow_left₀ (rootPos c) r 2).trans t.le
  rw [sq] at i
  have j : |c| ≤ (D:ℤ) := by exact_mod_cast i
  exact mem_product.mpr ⟨mem_range.mpr u,mem_Icc.mpr (abs_le.mp j)⟩

theorem smallBox : ∃ S : Finset State, (0,0) ∈ S ∧ ∀ w ∈ S, small w ∧
    ∀ u, small u → u ∈ S := by
  obtain ⟨S,g⟩ := box 10000000
  have h : ∀ w, small w → w ∈ S := by
    rintro ⟨l,c⟩ ⟨e,v⟩
    change l=0 at e
    subst l
    have d : depth 0 c = 0 := by have := FuseState.le 0 c;omega
    apply g
    simpa [V,cost,base,d] using (show root c ≤ 10000000 from v)
  have t (w) (u : small w) : w ∈ S.filter small := mem_filter.mpr ⟨h w u,u⟩
  exact ⟨_,t _ ⟨rfl,by norm_num [root]⟩,fun _ l => ⟨(mem_filter.mp l).2,t⟩⟩

theorem barrier (f : State → ℝ) (z : f (0,0)=0)
    (cap : ∀ w, f w ≤ 1)
    (avg : ∀ w, 2*f w ≤ f (lo w)+f (hi w))
    (m : ℝ) (nonneg : 0 ≤ m) (bd : ∀ w, small w → f w ≤ m)
    (ε : ℝ) (e : 0 < ε) : ∀ w, f w-ε*V w ≤ m := by
  let F := fun w => f w-ε*V w
  by_contra! u
  obtain ⟨w,u⟩ := u
  obtain ⟨S,g⟩ := box (1/ε)
  have inside (x) (p : m < F x) : x ∈ S := by
    apply g
    rw [le_div_iff₀ e]
    unfold F at p
    linarith [cap x]
  obtain ⟨v,_,h⟩ := exists_max_image S F ⟨w,inside w u⟩
  have a : m < F v := lt_of_lt_of_le u (h w (inside w u))
  have top (x) : F x ≤ F v := by
    by_cases p : m < F x
    · exact h x (inside x p)
    exact (le_of_not_gt p).trans a.le
  have start : F (0,0) < F v := by
    apply lt_of_le_of_lt _ a
    unfold F
    rw [z]
    exact (sub_nonpos.mpr (mul_nonneg e.le (pos _))).trans nonneg
  have step (x) (p : F (lo x)<F v ∨ F (hi x)<F v) : F x < F v := by
    by_cases t : small x
    · exact lt_of_le_of_lt ((sub_le_self (f x) (mul_nonneg e.le (pos x))).trans (bd x t)) a
    have y : 2*F x ≤ F (lo x)+F (hi x) := by
      unfold F
      linarith only [avg x,mul_le_mul_of_nonneg_left (outside x t) e.le]
    rcases p with p|p <;> linarith only [y,p,top (lo x),top (hi x)]
  exact (lt_irrefl _) (FuseReach.all (P:=fun x => F x < F v) start step v)

theorem vanish (f : State → ℝ) (z : f (0,0)=0) (cap : ∀ w, f w ≤ 1)
    (avg : ∀ w, 2*f w ≤ f (lo w)+f (hi w)) (w : State) : f w ≤ 0 := by
  obtain ⟨S,s,h⟩ := smallBox
  obtain ⟨v,_,t⟩ := exists_max_image S f ⟨_,s⟩
  have e := t _ s
  rw [z] at e
  have bd (x) (p : small x) := t x ((h _ s).2 x p)
  have top (x) : f x ≤ f v := by
    by_contra! j
    let ε := (f x-f v)/(V x+1)
    have g : 0 < V x+1 := by linarith [pos x]
    have b : 0 < ε := div_pos (sub_pos.mpr j) g
    have y : ε*(V x+1) = f x-f v := div_mul_cancel₀ _ g.ne'
    linarith only [b,y,barrier f z cap avg _ e bd ε b x]
  apply (top w).trans
  by_contra! p
  have step (x) (q : f (lo x)<f v ∨ f (hi x)<f v) : f x < f v := by
    rcases q with q|q <;> linarith only [avg x,q,top (lo x),top (hi x)]
  exact (lt_irrefl _) (FuseReach.all (P:=fun x => f x < f v) (z.trans_lt p) step v)
#print axioms vanish
end
end FuseMaximum
