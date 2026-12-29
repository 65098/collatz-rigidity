import FloorColor

/-! A fixed shortcut clock gives an antichain without a return-time sieve. -/
namespace FloorColor
open Finset Clock24 CrossScale Q3ShellCount UnitWord
noncomputable section
variable {b h k u z j : ℕ} {P : ℕ → Prop} {A : Finset ℕ}

theorem fiber (r : 4 ≤ z)
    (q : ∀ b ∈ A, b%2=1 ∧ b%3≠0 ∧ run b j=z ∧ FloorWord.peak b j) :
    (∑ b ∈ A, (1:ℝ)/b) ≤ 2*RecordAntichain.C*(1/z) := by
  have g := FloorWord.mass (t:=fun _ => j) (fun _ _ _ _ h => False.elim (lt_irrefl _ h)) q
  have d : 0 < (z:ℝ) := by positivity
  rw [←mul_div_assoc,mul_one,le_div_iff₀ d,sum_mul]
  apply le_trans _ (mul_le_mul_of_nonneg_left g (by norm_num : (0:ℝ) ≤ 2))
  rw [mul_sum]
  apply sum_le_sum
  intro b hb
  obtain ⟨o,_,e,p⟩ := q b hb
  have a := FloorWord.point r o e p
  rw [one_div,inv_mul_le_iff₀ (by exact_mod_cast (show 0<b by omega)),mul_comm (b:ℝ)]
  exact a

theorem fixed (a : 3≤k) (u : ℕ)
    (q : ∀ b ∈ A, b%2=1 ∧ b%3≠0 ∧ FloorWord.peak b j ∧ admissible P k (run b j)) :
    (∑ b ∈ A, (1:ℝ)/b) ≤ 2*RecordAntichain.C*(mass P k u+1000*(999/1000:ℝ)^u) := by
  let f := fun b => run b j
  have d (z) (hz : z ∈ A.image f) : admissible P k z := by
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hz
    exact (q b hb).2.2.2
  have pc := RecordAntichain.C_pos
  apply le_trans _ (mul_le_mul_of_nonneg_left (sum d u) (by positivity : 0 ≤ 2*RecordAntichain.C))
  rw [←sum_fiberwise_of_maps_to (g:=f) (t:=A.image f) (fun b hb => mem_image_of_mem _ hb),mul_sum]
  apply sum_le_sum
  intro z hz
  apply fiber (j:=j) (small a (d z hz))
  intro b hb
  obtain ⟨m,e⟩ := mem_filter.mp hb
  exact ⟨(q b m).1,(q b m).2.1,e,(q b m).2.2.1⟩

theorem harmonic (a : 3≤k) (_l : k≤h)
    (q : ∀ b ∈ A, 2^k ≤ b ∧ b < 2^(h+1) ∧ b%2=1 ∧ b%3≠0 ∧ ∀ t≤10*h, P (run b t)) :
    (∑ b ∈ A, (1:ℝ)/b) ≤ ((8:ℝ)*h+1)*(2*RecordAntichain.C)*
      (mass P k u+1000*(999/1000:ℝ)^u) := by
  have pick (b) (hb : b ∈ A) :=
    cut a (q b hb).1 (q b hb).2.1 (q b hb).2.2.1 (q b hb).2.2.2.2
  choose! t v using pick
  rw [←sum_fiberwise_of_maps_to (g:=t) (t:=range (8*h+1))
    (fun b hb => mem_range.mpr (Nat.lt_succ_of_le (v b hb).1))]
  apply le_trans (b:=∑ _i ∈ range (8*h+1),
    2*RecordAntichain.C*(mass P k u+1000*(999/1000:ℝ)^u))
  · apply sum_le_sum
    intro j _
    apply fixed (j:=j) a u
    intro b hb
    obtain ⟨m,rfl⟩ := mem_filter.mp hb
    exact ⟨(q b m).2.2.1,(q b m).2.2.2.1,(v b m).2⟩
  rw [sum_const,card_range,nsmul_eq_mul]
  push_cast
  exact le_of_eq (mul_assoc ..).symm

#print axioms harmonic
end
end FloorColor
