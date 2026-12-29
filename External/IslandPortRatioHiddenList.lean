-- Lean 4.30.0-rc2. One list charge for all m tables; retain the ordered prefix simultaneously.
import IslandPortRatioLotReserve
import ForestHiddenPrefix
namespace IslandPortRatioHiddenList
open ForestHiddenBlock ForestHiddenPrefix StripPoolBlind StripPoolSample StripPoolPolicy
open IslandPortRatioLotMask IslandPortRatioPoolWord IslandPortRatioOrdered
open ForestGateFamily ForestPoolPairs GuardDualSlope Finset Classical StripPoolAfter
open StripNearTest StripPreSpan StripPoolCharge
noncomputable section
variable {n m : ℕ} {pol : Policy n} {f : ℕ → Sample n} {E Y Z : Finset ℕ}
def exponent (n m : ℕ) := (969-48*m)*height n/1000
def allowance (n m : ℕ) := (963-48*m)*height n/1000
def Safe (f : ℕ → Sample n) (E Z : Finset ℕ) (y : ℕ) :=
  ∃ r, RowsAt f y E r ∧ ∀ i∈E,∀ j b,∀ z,
    (z∈Z ∧ z∈shell n ∨ ∃ k, k ≤ i ∧ z∈lot (f k)) →
    Strong n z (out (atRow (F f i) (r i)) j b)

theorem bound (a : 2^128≤n) (l : m≤20) {P : Pair n} (p : real P)
    (u : Z.card≤2^allowance n m) : (hit P Z).card≤2^(exponent n m-1) := by
  have h : 10000*(n+100)≤height n := by
    rw [height,Nat.le_div_iff_mul_le (by decide : 0<10)]
    have r : 1000≤n := by omega
    clear a
    obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le r
    ring_nf;omega
  have b : (n+1)*2≤2^(n+2) := by rw [pow_succ];exact Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
  apply (countHit p Z).trans
  apply (Nat.mul_le_mul b (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ u))).trans
  unfold factor speed tol g allowance exponent
  rw [←pow_add,mul_comm 2 (2^_),←pow_succ,←pow_add,←pow_add]
  apply Nat.pow_le_pow_right (by decide)
  rw [show 969-48*m=963-48*m+6 by omega,add_mul]
  omega

theorem clean (a : 2^128≤n) (o : Ordered (StripPoolPolicy.count n) (Done pol) f)
    (s : E⊆range (StripPoolPolicy.count n)) (ne : E.Nonempty)
    (h : ∀ y∈Y, Hidden f y E) (Z : Finset ℕ) :
    ∃ T⊆Y, Y.card≤T.card+(n+1)*2*(Z.card*factor n*(2*tol n)) ∧ ∀ y∈T, Safe f E Z y := by
  obtain ⟨i,t⟩ := ne
  have p : real (F f i) := peerReal (o.1 i (mem_range.mp (s t))).1.1
  refine ⟨Y \ hit (F f i) Z,sdiff_subset,
    card_le_card_sdiff_add_card.trans (Nat.add_le_add_left (countHit p Z) _),?_⟩
  intro y v
  obtain ⟨u,b⟩ := mem_sdiff.mp v
  obtain ⟨r,q,w⟩ := earlier a o s (h y u)
  refine ⟨r,q,?_⟩
  intro x e j c z g
  rcases g with ⟨g,l⟩|⟨k,k0,k1⟩
  · rw [q.2 x e i t j c]
    obtain ⟨d,r0,_⟩ := q.1 i t
    exact IslandPortRatioLotMask.clear a p d (by rwa [r0]) j c g l
  exact w x e k k0 j c z k1

theorem survive (a : 2^128≤n) (l : m≤20)
    (o : Ordered (StripPoolPolicy.count n) (Done pol) f)
    (s : E⊆range (StripPoolPolicy.count n)) (ne : E.Nonempty)
    (h : ∀ y∈Y, Hidden f y E) (v : 2^exponent n m<Y.card)
    (u : Z.card≤2^allowance n m) :
    ∃ T⊆Y, 2^(exponent n m-1)<T.card ∧ ∀ y∈T, Safe f E Z y := by
  obtain ⟨i,t⟩ := ne
  have p : real (F f i) := peerReal (o.1 i (mem_range.mp (s t))).1.1
  have b := bound a l p u
  have m0 : 1≤exponent n m := by
    have r := (StripPreSpan.size a (p.1.1.2 0).1).1
    unfold exponent
    have := Nat.mul_le_mul_right (height n) (show 1≤969-48*m by omega)
    rw [one_mul] at this;omega
  rw [show exponent n m=exponent n m-1+1 by omega,pow_succ] at v
  have z := card_le_card_sdiff_add_card (s:=Y) (t:=hit (F f i) Z)
  refine ⟨Y \ hit (F f i) Z,sdiff_subset,by omega,?_⟩
  intro y r
  obtain ⟨w,j⟩ := mem_sdiff.mp r
  obtain ⟨r0,q,k⟩ := earlier a o s (h y w)
  refine ⟨r0,q,?_⟩
  intro x e c d z0 z1
  rcases z1 with ⟨g,l0⟩|⟨x0,h0,h1⟩
  · rw [q.2 x e i t c d]
    obtain ⟨d0,r1,_⟩ := q.1 i t
    exact IslandPortRatioLotMask.clear a p d0 (by rwa [r1]) c d g l0
  exact k x e x0 h0 c d z0 h1
#print axioms clean
#print axioms survive
end
end IslandPortRatioHiddenList
