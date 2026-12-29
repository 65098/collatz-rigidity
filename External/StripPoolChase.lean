-- Lean 4.30.0-rc2. A clock-only upper bound on the total of all independently chosen pursuits.
import StripPoolSpan
namespace StripPoolChase
open GuardDualFuture ForestGateFamily GuardDualTable StripPoolAfter StripPoolClock
open StripNearTest StripPreSpan StripPoolCharge FloorVisits CrossScale Clock24 Finset
noncomputable section
theorem bound {n m : ℕ} (a : 2^128≤n) (x z t p d : ℕ → ℕ)
    (land : ∀ i≤m, z i∈shell n ∧ Landing (2^height n) (x i) (z i) (t i) ∧ t i≤M n)
    (edge : ∀ i<m, Strong n (z i) (z (i+1)) ∧ Close (4*prec n) (x i) (x (i+1)) ∧
      t i+p i=t (i+1)+p (i+1) ∧ p i+d i≤early n ∧ p (i+1)+d i≤early n)
    (ord : ∀ i<m, odds (x i) (t i)+odds (z i) (p i) <
      odds (x (i+1)) (t (i+1))+odds (z (i+1)) (p (i+1))) :
    let G := fun i h => odds (z i) (p i+h)-odds (z i) (p i)
    m + (∑ i ∈ range m, (G i (d i)-G (i+1) (d i))) ≤ max (p 0) (p m) := by
  intro G
  have initial (k : ℕ) (w : k≤m) (l : k≤StripPoolClock.early n+1) :
      k + (∑ i ∈ range k, (G i (d i)-G (i+1) (d i))) ≤ max (p 0) (p k) := by
    have low := ForestSuffixBudget.budget (m:=k) a x z t p d
      (fun i v => land i (v.trans w)) (fun i v => edge i (v.trans_le w))
      (fun i v => ord i (v.trans_le w))
    have h := StripPoolSpan.loose a x l (fun i I => (edge i (I.trans_le w)).2.1)
    have sync (i) (I : i≤m) : t 0+p 0=t i+p i := by
      induction i with
      | zero => rfl
      | succ i ih => exact (ih (by omega)).trans (edge i (by omega)).2.2.1
    obtain ⟨z0,x0,b⟩ := land 0 (by omega)
    have u := StripPoolSpan.span a z0 x0 (land k w).2.1 b h (sync k w)
    dsimp only at low
    unfold G
    omega
  by_cases h : m≤StripPoolClock.early n+1
  · exact initial m le_rfl h
  have f := initial (StripPoolClock.early n+1) (by omega) le_rfl
  have u := (edge 0 (by omega)).2.2.2.1
  have v := (edge (StripPoolClock.early n) (by omega)).2.2.2.2
  omega
#print axioms bound
end
end StripPoolChase
