import FloorRefresh

namespace FloorRefresh
open Finset Clock24 CrossScale Q3ShellCount Classical
noncomputable section
variable {L r k : ℕ} {Z : Finset ℕ}

def alpha : ℝ := (21/20)^96 / (11/10)^50

theorem alpha_pos : 0 < alpha := by unfold alpha; positivity
theorem alpha_lt : alpha < 93/100 := by norm_num [alpha]

theorem shell (a : 96*r ≤ L) (s : Z ⊆ box L)
    (q : ∀ z ∈ Z, 50*r ≤ odds z (96*r)) :
    (∑ z ∈ Z, (1:ℝ)/z) ≤ alpha^r := by
  have sub : Z ⊆ (box L).filter (fun z => 50*r ≤ odds z (96*r)) :=
    fun z hz => mem_filter.mpr ⟨s hz,q z hz⟩
  have d := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card sub))
    (by positivity : (0:ℝ) ≤ 10^(96*r)*(11/10)^(50*r))).trans (RecordLong.eleven a (50*r))
  apply le_trans (b:=∑ _z ∈ Z, (1:ℝ)/2^L)
  · exact sum_le_sum fun z hz => one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast (mem_Ico.mp (s hz)).1)
  rw [sum_const,nsmul_eq_mul,←mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]
  apply le_trans ((le_div_iff₀ (by positivity)).mpr d)
  apply le_of_eq
  have t : (2:ℝ)^L = 2^(L-96*r)*2^(96*r) := by rw [←pow_add,Nat.sub_add_cancel a]
  rw [alpha,div_pow ((21/20:ℝ)^96),←pow_mul,←pow_mul,t,div_pow (21:ℝ),show (20:ℝ)=2*10 by norm_num,mul_pow]
  field_simp

theorem localMass (a : 96*r+3 ≤ k)
    (q : ∀ z ∈ Z, 2^(k-1) ≤ z ∧ z < 2^(k+96*r) ∧ 50*r ≤ odds z (96*r)) :
    (∑ z ∈ Z, (1:ℝ)/z) ≤ ((96:ℝ)*r+1)*alpha^r := by
  have f (z) (hz : z ∈ Z) : z.log2 ∈ Ico (k-1) (k+96*r) ∧ z ∈ box z.log2 := by
    obtain ⟨l,u,_⟩ := q z hz
    have p := ((Nat.two_pow_pos _).trans_le l).ne'
    exact ⟨mem_Ico.mpr ⟨(Nat.le_log2 p).mpr l,(Nat.log2_lt p).mpr u⟩,
      mem_Ico.mpr ⟨Nat.log2_self_le p,Nat.lt_log2_self⟩⟩
  rw [←sum_fiberwise_of_maps_to (g:=Nat.log2) (t:=Ico (k-1) (k+96*r))
    (fun z hz => (f z hz).1)]
  apply le_trans (b:=∑ _j ∈ Ico (k-1) (k+96*r), alpha^r)
  · apply sum_le_sum
    intro j hj
    have := (mem_Ico.mp hj).1
    apply shell (by omega : 96*r≤j) _ (fun z hz => (q z (mem_filter.mp hz).1).2.2)
    intro z hz
    obtain ⟨e,rfl⟩ := mem_filter.mp hz
    exact (f z e).2
  rw [sum_const,nsmul_eq_mul,Nat.card_Ico,show k+96*r-(k-1)=96*r+1 by omega]
  simp

def cost (r : ℕ) : ℝ := 1000*(999/1000:ℝ)^(96*r) + ((96:ℝ)*r+1)*alpha^r

def exception (k r z : ℕ) :=
  2^(k+96*r) ≤ z ∨ 50*r < odds z (96*r)

theorem tail {P : ℕ → Prop} (a : 96*r+3 ≤ k)
    (q : ∀ z ∈ Z, FloorColor.admissible P k z ∧ exception k r z) :
    (∑ z ∈ Z, (1:ℝ)/z) ≤ cost r := by
  rw [←sum_filter_add_sum_filter_not Z (fun z => 2^(k+96*r) ≤ z)]
  apply add_le_add
  · exact FloorColor.far fun z hz => ⟨(mem_filter.mp hz).2,(q z (mem_filter.mp hz).1).1.2.2⟩
  apply localMass a
  intro z hz
  obtain ⟨m,e⟩ := mem_filter.mp hz
  exact ⟨(q z m).1.1,lt_of_not_ge e,((q z m).2.resolve_left e).le⟩

#print axioms alpha_lt
#print axioms tail
end
end FloorRefresh
