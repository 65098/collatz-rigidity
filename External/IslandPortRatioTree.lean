-- Lean 4.30.0-rc2. Charge a position once across all nested columns.
import IslandPortRatioFork
import GuardDualTable
namespace IslandPortRatioTree
open IslandPortRatioFork IslandPortRatioReduced GuardDualTable ForestGateFamily Finset Classical
noncomputable section
theorem pre {n : ℕ} (D : Data n) (j : Fin (n+1)) {t : ℕ} (p : t≤D.h j+1) :
    diff (X D j) t=diff D.y t ∧ gap (X D j) t=gap D.y t := by
  have e : X D j%2^t=D.y%2^t := Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 p)
  obtain ⟨_,a,b⟩ := inherit e
  exact ⟨exactDiff e,by unfold gap;rw [a,b]⟩
theorem split {n : ℕ} (D : Data n) (j m : Fin (n+1)) {t k : ℕ}
    (u : 1≤k) (p : t≤D.h j+1) (q : t≤D.h m+1)
    (f : X D j%2^(t+1)≠X D m%2^(t+1))
    (a : (2:ℤ)^(k+1) ∣ diff (X D j) (t+1))
    (b : (2:ℤ)^(k+1) ∣ diff (X D m) (t+1)) : 2^k ∣ gap D.y t := by
  rw [← (pre D j p).2]
  exact fork u (by unfold X prefixAt;rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 p),
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 q)]) f a b

def hit (k x t : ℕ) := (2:ℤ)^(k+1) ∣ diff x (t+1)
def lock (S : Finset ℕ) (H x : ℕ) := (range H).filter fun t =>
  ∃ k, 1≤k ∧ ¬2^k ∣ gap x t ∧ ∀ y∈S, x%2^t=y%2^t → hit k y t
theorem budget {S : Finset ℕ} {H : ℕ} (s : S ⊆ range (2^H)) :
    (∑ x∈S, 2^(lock S H x).card) ≤ 2^H := by
  apply PathBudget.bound s (fun _ _ => filter_subset _ _)
  intro x a t b y c e
  obtain ⟨_,k,l,m,h⟩ := mem_filter.mp b
  by_contra p
  exact m (fork l e p (h x a rfl) (h y c e))

-- A hit can be witnessed by different columns on different rows.
def marks {n : ℕ} (S : Finset ℕ) (D : ℕ → Data n) (H x : ℕ) :=
  (range H).filter fun t => ∃ k, 1≤k ∧ ¬2^k ∣ gap x t ∧
    ∀ i∈S, x%2^t=(D i).y%2^t → ∃ j, t≤(D i).h j ∧ hit k (X (D i) j) t
theorem rows {n H : ℕ} (S : Finset ℕ) (D : ℕ → Data n)
    (p : ∀ i∈S, (D i).y<2^H) :
    (∑ x∈S.image (fun i => (D i).y), 2^(marks S D H x).card) ≤ 2^H := by
  let A := S.image (fun i => (D i).y)
  have a : A ⊆ range (2^H) := by
    intro x u
    obtain ⟨i,b,rfl⟩ := mem_image.mp u
    exact mem_range.mpr (p i b)
  apply le_trans _ (budget a)
  apply sum_le_sum
  intro x _
  apply Nat.pow_le_pow_right (by decide)
  apply card_le_card
  intro t u
  obtain ⟨b,k,l,v,h⟩ := mem_filter.mp u
  refine mem_filter.mpr ⟨b,k,l,v,?_⟩
  intro y d e
  obtain ⟨i,r,rfl⟩ := mem_image.mp d
  obtain ⟨j,w,g⟩ := h i r e
  unfold hit at *
  rwa [(pre (D i) j (Nat.succ_le_succ w)).1] at g
#print axioms split
#print axioms rows
end
end IslandPortRatioTree
