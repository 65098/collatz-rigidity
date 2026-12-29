import SpineShift
import TripleAverage
namespace SpineMass
open OddCharge TripleAverage HubVariance SpineShift CrossScale Clock24 ChargeLanding

-- Compare the clocks of y with those of any low point visited by y.
theorem low {x y i a t b u H : Nat}
    (free : ∀ j l, run x j=run x l → j=l)
    (p : run y a=run x t) (q : run (run y i) b=run x u)
    (small : odds y a ≤ odds x t + H) :
    odds y i + odds (run y i) b ≤ odds x u + H := by
  rw [← shifted] at q
  have e := (lock free p q).2
  rw [splitOdds] at e
  omega

theorem flat (n c : Nat) : bill (fun _ => c) n = n*c := by
  induction n with
  | zero => simp [bill]
  | succ n ih => rw [bill,ih,Nat.succ_mul]

-- Good starting cells classified by the exact pair (k,h).
-- f is surviving mass by label, e is discarded mass charged per step.
theorem mass (f e : Nat → Nat) (n K A D : Nat) (hn : 0<n)
    (budget : A ≤ bill f n + bill e K) (cost : ∀ i<K, e i ≤ D) :
    ∃ j<n, A ≤ n*f j + K*D := by
  obtain ⟨j,hj,r⟩ := peak f n hn
  have b := mono e (fun _ => D) K cost
  rw [flat] at b
  exact ⟨j,hj,by omega⟩

-- Finite weighted cells. Membership in a label implies the entire good path.
theorem block (w L M n K A D : Nat)
    (wt k h : Nat → Nat) (y l : Nat → Nat → Nat)
    (f : Nat → Nat → Nat) (e : Nat → Nat)
    (hn : 0<n) (cost : ∀ i<K, e i ≤ D)
    (budget : A ≤ bill (fun j => bill (f j) M) n + bill e K)
    (ok : ∀ j<n, ∀ r<M, 0<f j r →
      f j r ≤ wt r ∧ Arr w (y r 0) (k j) (h j) ∧ L+2*K ≤ k j ∧
      ∀ i<K, WordCover.EqWord L (2*y r i) (2*y r i+1) ∧
      WordCover.EqWord L (3*y r i+2) (2^(l r i)*y r (i+1)) ∧ l r i ≤ 2) :
    ∃ j<n, ∀ i≤K, ∀ g : Nat → Nat,
      (∀ r<M, Arr w (y r i) (k j-bill (l r) i) (h j-i) → wt r ≤ g r) →
      A ≤ n*bill g M + K*D := by
  obtain ⟨j,hj,rj⟩ := mass _ e n K A D hn budget cost
  refine ⟨j,hj,?_⟩
  intro i hi g cover
  have b : bill (f j) M ≤ bill g M := by
    apply mono
    intro r hr
    by_cases p : 0<f j r
    · obtain ⟨c,a,d,u⟩ := ok j hj r hr p
      exact Nat.le_trans c (cover r hr (chain w L (y r) (l r) _ _ K a d u i hi).1)
    · omega
  exact Nat.le_trans rj (Nat.add_le_add_right (Nat.mul_le_mul_left n b) _)

#print axioms low
#print axioms block
end SpineMass
