-- Lean 4.30.0-rc2. A row-dependent budget for every short extension.
import IslandPortKernel
import IslandPortThin
namespace IslandPortRelative
open IslandPortKernel IslandPortReturn GuardSourceTower Filter Classical
open IslandPortThick (Fits trivialBound)
noncomputable section
def Extend (S : ℕ → Finset ℕ) (b : ℕ → ℕ → ℝ) (w r M h x : ℕ) :=
  ∃ j, h+w+M<j ∧ 2^(j-(h+w))*b (h+w) (j-h) <
    ((fiber S (h+w) (x+2^(h+1)*r) j).card:ℝ)
def poor (S : ℕ → Finset ℕ) (b : ℕ → ℕ → ℝ) (w r M h : ℕ) :=
  (S h).filter fun x => ¬Extend S b w r M h x

def marked (S : ℕ → Finset ℕ) (b : ℕ → ℕ → ℝ) (w r M i : ℕ) :=
  if w ≤ i then (poor S b w r M (i-w)).image (fun x => x+2^(i-w+1)*r) else ∅

variable {S : ℕ → Finset ℕ} {b : ℕ → ℕ → ℝ} {w r M : ℕ}
theorem mark (S : ℕ → Finset ℕ) (b : ℕ → ℕ → ℝ) (w r M i : ℕ) :
    marked S b w r M (i+w)=(poor S b w r M i).image (fun x => x+2^(i+1)*r) := by
  simp [marked]

theorem size (u : Fits S) (v : r<2^w) (M : ℕ) : Fits (marked S b w r M) := by
  intro i y p
  unfold marked at p
  split at p
  · obtain ⟨x,t,rfl⟩ := Finset.mem_image.mp p
    have a := Finset.mem_range.mp (u _ (Finset.mem_filter.mp t).1)
    have e := Nat.mul_le_mul_left (2^(i-w+1)) v
    rw [Nat.mul_succ,← pow_add,show i-w+1+w=i+1 by omega] at e
    apply Finset.mem_range.mpr;omega
  simp at p

theorem trivialBound {A : ℕ → Finset ℕ} (u : Fits A) {i j : ℕ} (l : i≤j) (x : ℕ) :
    (fiber A i x j).card≤2^(j-i) := by
  rw [← Finset.card_range (2^(j-i))]
  apply Finset.card_le_card_of_injOn (fun y => y/2^(i+1))
  · intro y t
    apply Finset.mem_range.mpr
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _),← pow_add,show j-i+(i+1)=j+1 by omega]
    exact Finset.mem_range.mp (u _ (Finset.mem_filter.mp t).1)
  intro y p z q e
  have a := Nat.mod_add_div y (2^(i+1))
  have c := Nat.mod_add_div z (2^(i+1))
  change y/2^(i+1)=z/2^(i+1) at e
  rw [(Finset.mem_filter.mp p).2,e] at a
  rw [(Finset.mem_filter.mp q).2] at c
  exact a.symm.trans c

theorem inject (u : Fits S) {i j : ℕ} (l : i≤j) (x : ℕ) :
    (fiber (marked S b w r M) i x (j+w)).card ≤ (fiber S i x j).card := by
  have aux {y} (t : y∈fiber (marked S b w r M) i x (j+w)) :
      y%2^(j+1) ∈ fiber S i x j ∧ y=y%2^(j+1)+2^(j+1)*r := by
    obtain ⟨a,f⟩ := Finset.mem_filter.mp t
    rw [mark] at a
    obtain ⟨z,q,rfl⟩ := Finset.mem_image.mp a
    have g := (Finset.mem_filter.mp q).1
    have h := Nat.mod_eq_of_lt (Finset.mem_range.mp (u j g))
    have d := Nat.pow_dvd_pow 2 (by omega : i+1≤j+1)
    rw [← Nat.mod_mod_of_dvd _ d,Nat.add_mul_mod_self_left,h] at f
    rw [Nat.add_mul_mod_self_left,h]
    exact ⟨Finset.mem_filter.mpr ⟨g,f⟩,rfl⟩
  apply Finset.card_le_card_of_injOn (fun y => y%2^(j+1))
  · exact fun _ t => (aux t).1
  intro y t z q e
  exact (aux t).2.trans ((congrArg (fun a => a+2^(j+1)*r) e).trans (aux q).2.symm)


theorem paid {C : ℝ} (u : Fits S) (v : r<2^w) (s : Budget b C) (M : ℕ) :
    Summable (mass (poor S b w r M)) := by
  let A := marked S b w r M
  let k := fun i n : ℕ => (if n≤w+M then (1:ℝ) else 0) + b i n
  have sk : Budget k ((w:ℝ)+M+1+C) := by
    refine ⟨by have := s.1; positivity, fun i n => add_nonneg (by split <;> norm_num) (s.2.1 i n), ?_⟩
    intro i U
    unfold k
    rw [Finset.sum_add_distrib]
    apply add_le_add _ (s.2.2 i U)
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
    have a : (U.filter fun n => n≤w+M) ⊆ Finset.range (w+M+1) :=
      fun n e => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp e).2)
    have := Finset.card_le_card a
    rw [Finset.card_range] at this
    exact_mod_cast this
  have a : Fits A := size u v M
  have h : Summable (mass A) := by
    apply summable_of_sum_range_le (c:=((w:ℝ)+M+1+C)) (fun i => by unfold mass;positivity)
    intro H
    refine IslandPortKernel.cap a ?_ sk H
    intro i j l x t
    unfold k;split
    · apply le_trans _ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (s.2.1 i _)) (by positivity))
      rw [mul_one]; exact_mod_cast trivialBound a l x
    rename_i d
    rw [zero_add]
    have f : w ≤ i := by
      by_contra! p
      simp [A,marked,p.not_ge] at t
    have z := inject (b:=b) (w:=w) (r:=r) (M:=M) u (show i≤j-w by omega) x
    rw [Nat.sub_add_cancel (by omega : w≤j)] at z
    apply (Nat.cast_le.mpr z).trans
    change x∈marked S b w r M i at t
    rw [marked,if_pos f] at t
    obtain ⟨y,q,rfl⟩ := Finset.mem_image.mp t
    have e := (Finset.mem_filter.mp q).2
    unfold Extend at e
    push Not at e
    have m := e (j-w) (by omega)
    rw [Nat.sub_add_cancel f,show j-w-(i-w)=j-i by omega] at m
    exact m.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) (by omega)) (s.2.1 _ _))
  apply (((summable_nat_add_iff w).mpr h).mul_right ((2:ℝ)^w)).congr
  intro n
  unfold A mass
  rw [mark,Finset.card_image_of_injective _ (fun _ _ e => Nat.add_right_cancel e),
      show n+w+1=n+1+w by omega,pow_add]
  field_simp
variable {C : ℝ}
def nextSet (b : ℕ → ℕ → ℝ) (S : ℕ → Finset ℕ) (w M h : ℕ) :=
  (S h).filter fun x => ∀ r<2^w, Extend S b w r M h x

theorem retain (s0 : Budget b C) {S : ℕ → Finset ℕ} (u : Fits S)
    (n : ¬Summable (mass S)) (w M : ℕ) : ¬Summable (mass (nextSet b S w M)) := by
  intro s
  have z : Summable fun h => ∑ r∈Finset.range (2^w), mass (poor S b w r M) h :=
    summable_sum fun r a => paid u (Finset.mem_range.mp a) s0 M
  apply n
  apply Summable.of_nonneg_of_le (fun i => by unfold mass;positivity) _ (s.add z)
  intro h
  have sub : S h ⊆ nextSet b S w M h ∪ (Finset.range (2^w)).biUnion (fun r => poor S b w r M h) := by
    intro x m
    apply Finset.mem_union.mpr
    by_cases a : ∀ r<2^w, Extend S b w r M h x
    · exact .inl (Finset.mem_filter.mpr ⟨m,a⟩)
    push Not at a
    obtain ⟨r,l,g⟩ := a
    exact .inr (Finset.mem_biUnion.mpr ⟨r,Finset.mem_range.mpr l,Finset.mem_filter.mpr ⟨m,g⟩⟩)
  simp only [mass,← Finset.sum_div,← add_div,← Nat.cast_sum,← Nat.cast_add]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr ((Finset.card_le_card sub).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _)))) (by positivity)

#print axioms retain
end
end IslandPortRelative
