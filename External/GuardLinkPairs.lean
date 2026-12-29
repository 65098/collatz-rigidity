-- Lean 4.30.0-rc2. The entire bill is bounded by actual close pairs, counting the diagonal.
import GuardLinkEnergy
namespace GuardLinkPairs
open GuardLinkEnergy GuardLinkMean GuardDualTable GuardLinkFan GuardLinkSuffix GuardLinkCost
open GuardLinkTwinKeys GuardLinkLocalBins IslandPortRatioLevels Finset Classical
noncomputable section
variable {n : ℕ} {F : Data n} {j r k : Fin (n+1)} {L R : Finset ℕ} {z : ℕ}
variable {D : ℕ → Port n}
def pairs (F : Data n) (r k : Fin (n+1)) (D : ℕ → Port n) (R : Finset ℕ) :=
  ∑ v∈R, (R.filter fun w => src (D w)≤src (D v)+span n (F.h r) (F.h k) ∧
    src (D v)≤src (D w)+span n (F.h r) (F.h k)).card
theorem exact (F : Data n) (r k : Fin (n+1)) (D : ℕ → Port n) (R : Finset ℕ)
    (inj : Set.InjOn (fun v => src (D v)) R) :
    2*(∑ v∈R,(nearby F r k D R v).card) = pairs F r k D R + R.card := by
  let T := span n (F.h r) (F.h k)
  let u := fun v w => if src (D v)≤src (D w) ∧ src (D w)≤src (D v)+T then 1 else (0:ℕ)
  have e : (∑ v∈R,(nearby F r k D R v).card)=∑ v∈R,∑ w∈R,u v w := by
    simp only [nearby,card_filter,u,T]
  have q : (∑ v∈R,∑ w∈R,u v w)=∑ v∈R,∑ w∈R,u w v := sum_comm
  have c : R.card=∑ v∈R,∑ w∈R, if w=v then 1 else (0:ℕ) := by simp
  rw [e,two_mul,q,←q] 
  conv_lhs => rhs;rw [q]
  unfold pairs
  rw [c,←sum_add_distrib,←sum_add_distrib]
  apply sum_congr rfl
  intro v p
  rw [card_filter,←sum_add_distrib,←sum_add_distrib]
  apply sum_congr rfl
  intro w t
  by_cases h : w=v
  · subst w
    simp [u,T]
  have e : src (D v)≠src (D w) := fun z => h (inj t p z.symm)
  simp only [u,T,if_neg h]
  split_ifs <;> omega
theorem upper (F : Data n) (r k : Fin (n+1)) (D : ℕ → Port n) (R : Finset ℕ)
    (b : ℕ) (f : ℕ → ℕ → ℕ) (inj : Set.InjOn (fun v => src (D v)) R) :
    bill F r k D R b f ≤ pairs F r k D R := by
  have L : bill F r k D R b f+R.card≤2*(∑ v∈R,(nearby F r k D R v).card) := by
    have E : R.card=∑ _v∈R, (1:ℕ) := by simp
    unfold bill
    rw [E,←sum_add_distrib,mul_sum]
    apply sum_le_sum
    intro v p
    have H : 0<(nearby F r k D R v).card := card_pos.mpr
      ⟨v,mem_filter.mpr ⟨p,le_rfl,Nat.le_add_right ..⟩⟩
    unfold price
    omega
  rw [exact F r k D R inj] at L
  omega
theorem combined {B : Finset ℕ} (a : 2^128≤n) (l : F.h k<F.h r) (d : Ok F)
    (h : ∀ v∈R, Chosen F j r k L B z v (D v)) {b : ℕ}
    (f : ℕ → ℕ → ℕ) (fc : ∀ v∈R, GuardLinkPacked.cluster n (F.h k) (f v))
    (sched : ∀ W⊆R, ∀ i : ℕ → ℕ, ∀ y : ℕ,
      (∀ v∈W, i v∈(D v).S ∧ low (D v) (i v)=y) →
      Schedule D i (F.h k) W (F.h r) b) :
    R.card^2*(N n-1) ≤ (used R D).card * bill F r k D R b f ∧
    bill F r k D R b f ≤ min (pairs F r k D R) (R.card^2-(R.card-b)^2) := by
  have i := inject a l h
  have t := triangle F r k D R b f i
  exact ⟨averageOn a l d h f fc sched,le_min (upper F r k D R b f i) (by omega)⟩
#print axioms combined
end
end GuardLinkPairs
