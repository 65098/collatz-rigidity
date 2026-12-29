import SpineMass
import WidePacking
namespace SpineMedian
open OddCharge SpineShift CrossScale Clock24 ChargeLanding HubVariance
theorem crossing (f : Nat → Nat) (B M : Nat) (p : 0<B) (a : B ≤ 2*bill f M) :
    ∃ r<M, 2*bill f r < B ∧ B ≤ 2*bill f (r+1) := by
  induction M with
  | zero => simp [bill] at a; omega
  | succ M ih =>
    by_cases b : B ≤ 2*bill f M
    · obtain ⟨r,c,d⟩ := ih b
      exact ⟨r,by omega,d⟩
    · exact ⟨M,by omega,by omega,a⟩

theorem tail (f g : Nat → Nat) (r M : Nat) (h : r≤M)
    (c : ∀ i<M, r≤i → f i ≤ g i) :
    bill f M ≤ bill f r + bill g M := by
  induction M with
  | zero => simp [bill]
  | succ M ih =>
    by_cases t : r≤M
    · have a := ih t (fun i b => c i (by omega))
      have b := c M (by omega) t
      rw [bill,bill]; omega
    · rw [show r=M+1 by omega];omega

-- For all ordered two-valued partitions, the same pivot selects a heavy side.
theorem median (f : Nat → Nat) (M : Nat) (p : 0<bill f M) :
    ∃ r<M, ∀ (a g : Nat → Nat),
      (∀ i j, i≤j → j<M → a i ≤ a j ∧ a j ≤ a i + 1) →
      (∀ i<M, a i=a r → f i ≤ g i) → bill f M ≤ 2*bill g M := by
  obtain ⟨r,t,b,d⟩ := crossing f (bill f M) M p (by omega)
  refine ⟨r,t,?_⟩
  intro a g ord cov
  by_cases l : ∀ i<r+1, a i=a r
  · have e := mono f g (r+1) (fun i hi => cov i (by omega) (l i hi))
    have u : bill g (r+1) ≤ bill g M := by
      have aux (i n : Nat) (a : i≤n) : bill g i ≤ bill g n := by
        induction n with
        | zero => rw [show i=0 by omega]; exact Nat.le_refl _
        | succ n ih =>
          by_cases h : i≤n
          · have z := ih h; exact Nat.le_trans z (Nat.le_add_right _ _)
          · rw [show i=n+1 by omega]; exact Nat.le_refl _
      exact aux (r+1) M t
    omega
  · have eq : ∀ j<M, r≤j → a j=a r := by
      intro j hj h
      have u := ord r j h hj
      apply Nat.le_antisymm _ u.1
      apply Nat.le_of_not_lt
      intro v
      apply l
      intro i hi
      have x := ord i r (by omega) t
      have z := ord i j (by omega) hj
      omega
    have e := tail f g r M (by omega) (fun i hi h => cov i hi (eq i hi h))
    omega

theorem cut {w y b m k s h : Nat} (p : Arr w y k h) (q : Arr b y m s)
    (a : m≤k) : Arr w b (k-m) (h-s) := by
  have c := p.1
  have d := p.2
  rw [← Nat.add_sub_of_le a,shifted,q.1] at c
  rw [← Nat.add_sub_of_le a,splitOdds,q.1,q.2] at d
  exact ⟨c,by omega⟩

-- Both physical endpoints and both clocks, including the unchanged suffix.
theorem coupled (w b L : Nat) (y l : Nat → Nat) (k h m s N : Nat)
    (p : Arr w (y 0) k h) (q : Arr b (y 0) m s)
    (big : L+2*N ≤ m) (t : m≤k)
    (good : ∀ i<N, WordCover.EqWord L (2*y i) (2*y i+1) ∧
      WordCover.EqWord L (3*y i+2) (2^(l i)*y (i+1)) ∧ l i ≤ 2) :
    Arr w b (k-m) (h-s) ∧ ∀ i≤N,
    Arr b (y i) (m-bill l i) (s-i) ∧ Arr w (y i) (k-bill l i) (h-i) :=
  ⟨cut p q t,fun i hi =>
    ⟨(chain b L y l m s N q big good i hi).1,
     (chain w L y l k h N p (by omega) good i hi).1⟩⟩

#print axioms median
#print axioms coupled
end SpineMedian
