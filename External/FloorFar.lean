import RecordDyadic

/-! Sum over the distance from the landing threshold, without paying
for the original shell height. -/
namespace FloorFar
open Finset Clock24 CrossScale Q3ShellCount
noncomputable section
variable {Z : Finset ℕ} {z k u r d : ℕ}

theorem duration (l : 2^(k+u) ≤ z) (s : run z r < 2^k) : u < r := by
  have a : z ≤ 2^r * run z r :=
    (Nat.le_mul_of_pos_left _ (by positivity : 0<3^odds z r)).trans (OddCharge.ordered z r)
  have b := (l.trans a).trans_lt (Nat.mul_lt_mul_of_pos_left s (Nat.two_pow_pos r))
  rw [← pow_add] at b
  have := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp b
  omega

theorem shell (m : u ≤ k) (l : Z ⊆ box (k+d))
    (a : ∀ z ∈ Z, ∃ r ≥ u, run z r < 2^k ∧ ∀ j ≤ r, 10*j ≤ 19*odds z j) :
    (∑ z ∈ Z, 1/(z:ℝ)) ≤ (999/1000:ℝ)^(max u d) := by
  have b := RecordShell.long (h:=max u d) (by omega : max u d ≤ k+d) l (by
    intro z hz
    obtain ⟨r,p,q,t⟩ := a z hz
    exact t _ (max_le p (duration (mem_Ico.mp (l hz)).1 q).le))
  calc
    _ ≤ ∑ _z ∈ Z, (1:ℝ)/2^(k+d) := by
      apply sum_le_sum
      intro z hz
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (mem_Ico.mp (l hz)).1)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,←mul_div_assoc,mul_one,div_le_iff₀ (by positivity),mul_comm]
      exact b

theorem geometric (I : Finset ℕ) (u : ℕ) :
    (∑ d ∈ I, (999/1000:ℝ)^(max u d)) ≤ ((u:ℝ)+1000)*(999/1000:ℝ)^u := by
  rw [←sum_filter_add_sum_filter_not I (fun d => d<u),add_mul]
  apply add_le_add
  · apply le_trans (b:=∑ _d ∈ range u, (999/1000:ℝ)^u)
    · apply le_trans (b:=∑ _d ∈ I.filter (fun d => d<u), (999/1000:ℝ)^u)
      · exact le_of_eq (sum_congr rfl (fun d hd => by
          rw [max_eq_left (mem_filter.mp hd).2.le]))
      exact sum_le_sum_of_subset_of_nonneg
        (fun _ hd => mem_range.mpr (mem_filter.mp hd).2) (fun _ _ _ => by positivity)
    rw [sum_const,nsmul_eq_mul,card_range]
  · have b := RecordDyadic.geometric (K:=u) (I:=I.filter fun d => ¬d<u)
      (by norm_num : (0:ℝ) ≤ 999/1000) (by norm_num)
      (fun d hd => le_of_not_gt (mem_filter.mp hd).2)
    apply le_trans _ (b.trans_eq (by norm_num;ring))
    apply le_of_eq
    apply sum_congr rfl
    intro d hd
    rw [max_eq_right (le_of_not_gt (mem_filter.mp hd).2)]

theorem mass (m : u ≤ k)
    (a : ∀ z ∈ Z, 2^k ≤ z ∧ ∃ r ≥ u, run z r < 2^k ∧ ∀ j ≤ r, 10*j ≤ 19*odds z j) :
    (∑ z ∈ Z, 1/(z:ℝ)) ≤ ((u:ℝ)+1000)*(999/1000:ℝ)^u := by
  let f := fun z : ℕ => z.log2 - k
  apply le_trans _ (geometric (Z.image f) u)
  rw [←sum_fiberwise_of_maps_to (g:=f) (t:=Z.image f) (fun z hz => mem_image_of_mem _ hz)]
  apply sum_le_sum
  intro d _
  apply shell m _ (fun z hz => (a z (mem_filter.mp hz).1).2)
  intro z hz
  obtain ⟨e,b⟩ := mem_filter.mp hz
  have p := (Nat.two_pow_pos k).trans_le (a z e).1
  have l := (Nat.le_log2 p.ne').mpr (a z e).1
  rw [←b,show k+f z=z.log2 from Nat.add_sub_of_le l]
  exact mem_Ico.mpr ⟨Nat.log2_self_le p.ne',Nat.lt_log2_self⟩

#print axioms duration
#print axioms shell
#print axioms mass
end
end FloorFar
