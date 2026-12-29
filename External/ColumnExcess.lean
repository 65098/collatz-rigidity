import ColumnKernel
namespace ColumnExcess
open Finset Classical NearLanding NearSites NearColumns ColumnBill ColumnKernel
noncomputable section
variable {n H k b D : ℕ}

theorem cap {S : Finset ℕ} {M B : ℕ} (p : 0 < M) (w : M ≤ B)
    (u : ∀ z ∈ S, z ≤ B) (f : ℕ → ℕ) (r : ∀ z, f (z%M) = f z) :
    M*(∑ z ∈ S, f z) ≤ 2*B*(∑ z ∈ range M, f z) := by
  have m : ∀ i ∈ S, i%M ∈ range M := fun i _ => mem_range.mpr (Nat.mod_lt _ p)
  rw [←sum_fiberwise_of_maps_to (g:=fun i => i%M) m,mul_sum,mul_sum]
  apply sum_le_sum
  intro z _
  let V := S.filter fun i => i%M=z
  have l : V.card ≤ B/M+1 := by
    apply le_trans _ (card_range (B/M+1)).le
    apply card_le_card_of_injOn (fun i => i/M)
    · intro i a
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (u _ (mem_filter.mp a).1)))
    intro i a j q e
    change i/M = j/M at e
    have c := Nat.mod_add_div i M
    rw [(mem_filter.mp a).2,←(mem_filter.mp q).2,e,Nat.mod_add_div] at c
    exact c.symm
  have e : ∑ i ∈ V, f i = V.card*f z := by
    rw [←smul_eq_mul,←sum_const]
    exact sum_congr rfl fun i a => by rw [←r i,(mem_filter.mp a).2]
  rw [e,←mul_assoc]
  apply Nat.mul_le_mul_right
  apply (Nat.mul_le_mul_left M l).trans
  rw [mul_add,mul_one]
  have := Nat.mod_add_div B M
  omega

theorem level (d : 42*k ≤ 100*n) (B : b ∈ cuts n k) :
    ((∑ z ∈ sites n H k b, weight k (100*n-b) z : ℕ):ℝ) / 2^(100*n) ≤
      (D:ℝ)*((sites n H k b).card/ (2:ℝ)^b) +
      2*(tail k (100*n-b) D:ℝ)/(modulus k* (2:ℝ)^(100*n-b)) := by
  let S := sites n H k b
  let h := 100*n-b
  obtain ⟨l,r⟩ := mem_Icc.mp B
  have M : modulus k ≤ 2^b := by
    apply (Nat.pow_le_pow_left (by decide : 3 ≤ 2^2) (20*k)).trans
    rw [←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have pos : 0 < modulus k := by unfold modulus;positivity
  have e := cap pos M (S:=S) (fun _ a => (mem_Icc.mp (mem_filter.mp a).1).2)
    (excess k h D) (by intro z; unfold excess;rw [periodic])
  have g : ∑ z ∈ S, weight k h z ≤ S.card*(D*2^h) + ∑ z ∈ S, excess k h D z := by
    rw [←smul_eq_mul,←sum_const,←sum_add_distrib]
    exact sum_le_sum fun z _ => by unfold excess;omega
  have y : modulus k*(∑ z ∈ S, weight k h z) ≤
      modulus k*(S.card*(D*2^h)) + 2*2^b*tail k h D := by
    apply (Nat.mul_le_mul_left _ g).trans
    rw [mul_add]
    exact Nat.add_le_add_left e _
  have f : (modulus k:ℝ)*((∑ z ∈ S, weight k h z:ℕ):ℝ) ≤
      modulus k*((S.card:ℝ)*(D*2^h)) + 2*2^b*(tail k h D:ℝ) := by exact_mod_cast y
  have a : (2:ℝ)^(100*n) = 2^b*2^h := by rw [←pow_add,Nat.add_sub_of_le (by omega : b ≤ 100*n)]
  rw [a]
  dsimp only [h,S] at f ⊢
  field_simp
  linarith only [f]

def noise (k D : ℕ) : ℝ :=
  (∑ h ∈ Icc k (2*k), 2*(tail k h D:ℝ)/(modulus k*(2:ℝ)^h)) / (k+1:ℕ)

theorem control (p : 2 ≤ k) (d : 42*k ≤ 100*n) :
    ((normal n H k k).card:ℝ)/2^(100*n) ≤ (D:ℝ)*mean n H k + noise k D := by
  have u := (cover (H:=H) p (by omega : 20*k ≤ 100*n)).trans (paid (by omega))
  have y : ((k+1:ℕ):ℝ)*(normal n H k k).card ≤
      ∑ b ∈ cuts n k, ((∑ z ∈ sites n H k b, weight k (100*n-b) z : ℕ):ℝ) := by
    exact_mod_cast u
  have w := (div_le_div_of_nonneg_right y (by positivity : (0:ℝ) ≤ 2^(100*n)))
  rw [sum_div] at w
  have z := w.trans (sum_le_sum (fun _ B => level (H:=H) (D:=D) d B))
  rw [sum_add_distrib,←mul_sum] at z
  let F := fun h => 2*(tail k h D:ℝ)/(modulus k*(2:ℝ)^h)
  have g : ∑ b ∈ cuts n k, F (100*n-b) ≤ ∑ h ∈ Icc k (2*k), F h := by
    let A := (cuts n k).image (fun b => 100*n-b)
    have sub : A ⊆ Icc k (2*k) := by
      intro i a
      obtain ⟨b,B,rfl⟩ := mem_image.mp a
      obtain ⟨l,r⟩ := mem_Icc.mp B
      exact mem_Icc.mpr (by omega)
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by unfold F;positivity))
    unfold A
    rw [sum_image]
    intro i I j J a
    have := (mem_Icc.mp I).2
    have := (mem_Icc.mp J).2
    dsimp at a
    omega
  have e := z.trans (add_le_add_right g _)
  have a : (cuts n k).card = k+1 := by unfold cuts;rw [Nat.card_Icc];omega
  unfold mean noise
  rw [a,←mul_div_assoc,←add_div,le_div_iff₀ (by positivity),div_mul_eq_mul_div,mul_comm]
  exact e
#print axioms control
end
end ColumnExcess
