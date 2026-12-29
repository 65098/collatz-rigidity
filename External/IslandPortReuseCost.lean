-- Lean 4.30.0-rc2. Pay for overlapping label sets via a conditional subtree bound.
import IslandPortLate
namespace IslandPortReuseCost
open IslandPortDeadline IslandPortFamilyCost IslandPortFresh Classical
noncomputable section
variable {H w Q d h x r j : ℕ} {A : Finset ℕ} {α : Type*}

def Reads (A : Finset ℕ) (Y : ℕ → Finset α) (F : ℕ → Finset ℕ) :=
  ∀ y∈A, ∀ i∈F y, ∀ z∈A, ∀ c∈Y y, c∈Y z → y%2^i=z%2^i →
    ∃ side : ℕ, CrossScale.run (y+side) i%2=CrossScale.run (z+side) i%2

theorem joint (p : Group H w Q d h x r j A) (F : ℕ → Finset ℕ)
    (b : Fresh h w j A F) (C : Finset α) (Y : ℕ → Finset α)
    (a : ∀ y∈A, Y y⊆C) (u : Reads A Y F) :
    (∑ y∈A, (Y y).card*2^(F y).card) ≤ C.card*2^(j-(h+w)) := by
  have total (y : ℕ) (t : y∈A) :
      (Y y).card*2^(F y).card=∑ c∈C, if c∈Y y then 2^(F y).card else 0 := by
    rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul]
    have v : C.filter (fun c => c∈Y y)=Y y := by
      ext c; simp only [Finset.mem_filter];exact and_iff_right_of_imp (fun e => a y t e)
    rw [v]
  rw [Finset.sum_congr rfl total,Finset.sum_comm,← smul_eq_mul]
  apply Finset.sum_le_card_nsmul
  intro c _
  rw [← Finset.sum_filter]
  let T := A.filter fun y => c∈Y y
  have s : T ⊆ A := Finset.filter_subset _ _
  have l := p.1
  have e : T ⊆ Finset.range (2^(j+1)) := fun y t =>
    IslandPortGrove.fits w Q 0 j ((family p).2.2 y (s t)).1
  have z : ∀ y∈T, F y ⊆ Finset.range (j+1) :=
    fun y t i m => Finset.mem_range.mpr (Finset.mem_Ico.mp (b y (s t) m)).2
  have v : ∀ y∈T, ∀ i∈F y, ∀ Z∈T, y%2^i=Z%2^i → y%2^(i+1)=Z%2^(i+1) := by
    intro y t i m Z q g
    obtain ⟨side,k⟩ := u y (s t) i m Z (s q) c (Finset.mem_filter.mp t).2 (Finset.mem_filter.mp q).2 g
    exact Nat.ModEq.add_right_cancel' side (digit (Nat.ModEq.add_right side g) k)
  have g := PathBudget.subtree e z v (show h+1+w≤j+1 by omega) T (Finset.Subset.refl _)
    (fun y t Z q => (p.2.2.2 y (s t)).2.1.trans (p.2.2.2 Z (s q)).2.1.symm)
  rw [show j+1-(h+1+w)=j-(h+w) by omega] at g
  apply le_trans _ g
  apply Finset.sum_le_sum
  intro y t
  have V : (F y).filter (fun i => h+1+w ≤ i)=F y :=
    Finset.filter_true_of_mem (fun i m => (Finset.mem_Ico.mp (b y (s t) m)).1)
  unfold PathBudget.weight
  rw [V]

theorem growth (p : Group H w Q d h x r j A) (F : ℕ → Finset ℕ)
    (b : Fresh h w j A F) (C : Finset α) (Y : ℕ → Finset α)
    (a : ∀ y∈A, Y y⊆C) (u : Reads A Y F)
    {P R : ℕ} (t : ∀ y∈A, 2^P≤(Y y).card)
    (v : ∀ y∈A, 2^R*(j-(h+w)+1)^2≤2^(F y).card) :
    2^(P+R) < C.card := by
  have g := joint p F b C Y a u
  apply Nat.lt_of_mul_lt_mul_right (a:=2^(j-(h+w)))
  calc
    _ < 2^(P+R)*(A.card*(j-(h+w)+1)^2) :=
      Nat.mul_lt_mul_of_pos_left p.2.2.1 (Nat.two_pow_pos _)
    _ = A.card*(2^P*(2^R*(j-(h+w)+1)^2)) := by rw [pow_add];ring
    _ ≤ _ := by
      rw [← smul_eq_mul,← Finset.sum_const]
      exact (Finset.sum_le_sum fun y q => Nat.mul_le_mul (t y q) (v y q)).trans g

def Pays (H w Q R : ℕ) (C : ℕ → ℕ → Finset α) :=
  ∀ d h x, x∈forest H w Q (d+1) h →
    ∃ r j A F, Group H w Q d h x r j A ∧ Fresh h w j A F ∧
      (∀ y∈A, C j y⊆C h x) ∧ Reads A (C j) F ∧
      ∀ y∈A, 2^R*(j-(h+w)+1)^2≤2^(F y).card

theorem generations {R : ℕ} (C : ℕ → ℕ → Finset α)
    (leaf : ∀ h x, x∈forest H w Q 0 h → (C h x).Nonempty)
    (pay : Pays H w Q R C) (p : x∈forest H w Q d h) :
    2^(d*R) ≤ (C h x).card := by
  induction d generalizing h x with
  | zero => simpa using (show 1≤(C h x).card from Finset.card_pos.mpr (leaf h x p))
  | succ d ih =>
    obtain ⟨r,j,A,F,g,b,a,u,v⟩ := pay d h x p
    rw [Nat.succ_mul]
    exact (growth g F b _ _ a u (fun y m => ih (g.2.2.2 y m).1) v).le
#print axioms generations
end
end IslandPortReuseCost
