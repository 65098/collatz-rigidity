-- Lean 4.30.0-rc2. The conditional information deficit is charged in fresh bits only.
import IslandPortGrove
namespace IslandPortFamilyCost
open IslandPortGrove GuardSourceGrid Classical
noncomputable section
variable {w M d h x r j : ℕ} {A : Finset ℕ}

def Fresh (h w j : ℕ) (A : Finset ℕ) (F : ℕ → Finset ℕ) :=
  ∀ y∈A, F y ⊆ Finset.Ico (h+1+w) (j+1)

theorem budget {α : Type*} (p : Family w M d h x r j A)
    (F : ℕ → Finset ℕ) (f : ℕ → α) (Y : Finset α) (a : ∀ y∈A, f y∈Y)
    (b : Fresh h w j A F)
    (u : ∀ y∈A, ∀ i∈F y, ∀ z∈A, f y=f z → y%2^i=z%2^i → y%2^(i+1)=z%2^(i+1)) :
    (∑ y∈A, 2^(F y).card) ≤ Y.card*2^(j-(h+w)) := by
  rw [← Finset.sum_fiberwise_of_maps_to (g:=f) (t:=Y) a,← smul_eq_mul]
  apply Finset.sum_le_card_nsmul
  intro c _
  let T := A.filter fun y => f y=c
  have s : T ⊆ A := Finset.filter_subset _ _
  have l := p.1
  have e : T ⊆ Finset.range (2^(j+1)) := fun y t => fits w M d j (p.2.2 y (s t)).1
  have z : ∀ y∈T, F y ⊆ Finset.range (j+1) :=
    fun y t i m => Finset.mem_range.mpr (Finset.mem_Ico.mp (b y (s t) m)).2
  have g := PathBudget.subtree e z
    (fun y t i m Z q => u y (s t) i m Z (s q)
      ((Finset.mem_filter.mp t).2.trans (Finset.mem_filter.mp q).2.symm))
    (show h+1+w≤j+1 by omega) T (Finset.Subset.refl _)
    (fun y t Z q => (p.2.2 y (s t)).2.1.trans (p.2.2 Z (s q)).2.1.symm)
  rw [show j+1-(h+1+w)=j-(h+w) by omega] at g
  apply le_trans _ g
  apply Finset.sum_le_sum
  intro y t
  have v : (F y).filter (fun i => h+1+w ≤ i)=F y :=
    Finset.filter_true_of_mem (fun i m => (Finset.mem_Ico.mp (b y (s t) m)).1)
  unfold PathBudget.weight
  rw [v]

theorem price {α : Type*} (p : Family w M d h x r j A)
    (F : ℕ → Finset ℕ) (f : ℕ → α) (Y : Finset α) (a : ∀ y∈A, f y∈Y)
    (b : Fresh h w j A F)
    (u : ∀ y∈A, ∀ i∈F y, ∀ z∈A, f y=f z → y%2^i=z%2^i → y%2^(i+1)=z%2^(i+1))
    (B : ℕ) (t : ∀ y∈A, B≤(F y).card) :
    2^B < Y.card*(j-(h+w)+1)^2 := by
  have g := budget p F f Y a b u
  have e : A.card*2^B≤Y.card*2^(j-(h+w)) := by
    rw [← smul_eq_mul,← Finset.sum_const]
    exact (Finset.sum_le_sum fun y q => Nat.pow_le_pow_right (by decide : 0<2) (t y q)).trans g
  apply Nat.lt_of_mul_lt_mul_right (a:=2^(j-(h+w)))
  calc
    _ < 2^B*(A.card*(j-(h+w)+1)^2) := Nat.mul_lt_mul_of_pos_left p.2.1 (Nat.two_pow_pos _)
    _ = A.card*2^B*(j-(h+w)+1)^2 := by ring
    _ ≤ _ := (Nat.mul_le_mul_right _ e).trans_eq (by ring)

theorem old {α : Type*} (p : Family w M d h x r j A) (F : ℕ → Finset ℕ)
    (f : ℕ → α) (v : ∀ y∈A, f y=f x) (b : Fresh h w j A F)
    (u : ∀ y∈A, ∀ i∈F y, ∀ z∈A, f y=f z → y%2^i=z%2^i → y%2^(i+1)=z%2^(i+1))
    (B : ℕ) (t : ∀ y∈A, B≤(F y).card) :
    2^B < (j-(h+w)+1)^2 := by
  simpa using price p F f {f x} (fun y q => Finset.mem_singleton.mpr (v y q)) b u B t
#print axioms budget
#print axioms old
end
end IslandPortFamilyCost
