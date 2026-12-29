import FloorBits

/-! Residue averages as contiguous progressions for real observables. -/
namespace FloorBitsPrefix
open Finset Q3ShellCount
noncomputable section
variable {h r u : ℕ} {A : Finset ℕ}

def avg (f : ℕ → ℝ) (h r u : ℕ) :=
  (∑ x ∈ FloorBits.col (box h) r u, f x)/(2:ℝ)^(h-r)

def B (f : ℕ → ℝ) (h r : ℕ) :=
  (∑ u ∈ range (2^r), (avg f h (r+1) u-avg f h (r+1) (u+2^r))^2)/(4*(2:ℝ)^r)

def bit (A : Finset ℕ) (x : ℕ) : ℝ := if x ∈ A then 1 else 0

theorem col (l : r≤h) (m : u<2^r) :
    FloorBits.col (box h) r u =
      (Ico (2^(h-r)) (2*2^(h-r))).image (fun t => u+2^r*t) := by
  have j : Function.Injective (fun t : ℕ => u+2^r*t) :=
    fun _ _ e => Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) (Nat.add_left_cancel e)
  symm
  apply eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
    obtain ⟨p,q⟩ := mem_Ico.mp ht
    have a := Nat.mul_le_mul_left (2^r) p
    have b := Nat.mul_le_mul_left (2^r) q
    rw [←pow_add,Nat.add_sub_of_le l] at a
    rw [Nat.mul_succ,mul_left_comm,←pow_add,Nat.add_sub_of_le l] at b
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by rw [pow_succ']; omega⟩,
      by rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt m]⟩
  rw [card_image_of_injective _ j,Nat.card_Ico,FloorBits.capacity l m]
  omega

theorem «prefix» (f : ℕ → ℝ) (l : r≤h) (m : u<2^r) :
    avg f h r u = (∑ t ∈ Ico (2^(h-r)) (2*2^(h-r)), f (u+2^r*t))/(2:ℝ)^(h-r) := by
  rw [avg,col l m,sum_image]
  exact fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) (Nat.add_left_cancel e)

theorem avg_bit (a : A ⊆ box h) (r u : ℕ) : avg (bit A) h r u = FloorBits.avg A h r u := by
  have t : (FloorBits.col (box h) r u).filter (· ∈ A) = FloorBits.col A r u := by
    ext x
    simp only [FloorBits.col,mem_filter]
    exact ⟨fun x => ⟨x.2,x.1.2⟩,fun x => ⟨⟨a x.1,x.2⟩,x.1⟩⟩
  unfold avg FloorBits.avg bit
  rw [←sum_filter,t,sum_const,nsmul_eq_mul,mul_one]

theorem B_bit (a : A ⊆ box h) (r : ℕ) : B (bit A) h r = FloorBits.B A h r := by
  simp only [B,FloorBits.B,avg_bit a]

#print axioms FloorBitsPrefix.prefix
#print axioms B_bit
end
end FloorBitsPrefix
