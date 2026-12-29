-- Lean 4.30.0-rc2. Quantifiers: after the rectangle, after arbitrary subfamilies.
import IslandPortRatioQuietGraph
namespace IslandPortRatioQuietAdaptive
open IslandPortRatioQuietPost ForestGateFamily ForestPoolPairs StripPoolSample StripPoolBlind
open StripPoolAfter StripPoolCharge IslandPortRatioFineJoint Finset Classical
noncomputable section
variable {n k : ℕ} {f : ℕ → Sample n} {E W A B : Finset ℕ}
def Game (f : ℕ → Sample n) (E A B : Finset ℕ) :=
  ∀ (L R : ℕ → Finset ℕ) (K m : ℕ), (∀ x∈A,(L x).card≤K) → (∀ y∈B,(R y).card≤K) →
    m+K*2^(speed n+7)≤A.card → m+K*2^(speed n+7)≤B.card →
    ∃ M : Finset (ℕ × ℕ),M.card=m ∧
      (∀ z∈M,z.1∈A ∧ z.2∈B ∧ Clear f E (L z.1) z.2 ∧ Clear f E (R z.2) z.1) ∧
      Set.InjOn Prod.fst (M : Set (ℕ × ℕ)) ∧ Set.InjOn Prod.snd (M : Set (ℕ × ℕ))
theorem game (a : 2^128≤n) (p : ∀ i∈E,real (F f i))
    (c : Complex f E W k) (s : A⊆W) (t : B⊆W) : Game f E A B := by
  intro L R K m u v h j
  choose D _ b g using fun Z => IslandPortRatioQuietPost.erase a p c Z
  have e : K*2^(speed n+7)=2*(K*factor n*2) := by
    unfold factor
    rw [show speed n+7=speed n+5+2 by omega,pow_add]
    ring
  rw [e] at h j
  obtain ⟨M,r,w,i,l⟩ := IslandPortRatioQuietGraph.matching
    (L:=fun x => D (L x)) (R:=fun y => D (R y))
    (fun x z => (b (L x)).trans (Nat.mul_le_mul_right 2 (Nat.mul_le_mul_right _ (u x z))))
    (fun y z => (b (R y)).trans (Nat.mul_le_mul_right 2 (Nat.mul_le_mul_right _ (v y z)))) m h j
  refine ⟨M,r,?_,i,l⟩
  intro z Z
  obtain ⟨x,y,H,J⟩ := w z Z
  exact ⟨x,y,g _ _ (t y) H,g _ _ (s x) J⟩
theorem cost (a : 2^128≤n) :
    2^(86*height n/100-1)+2^(859*height n/1000)*2^(speed n+7)≤2^(86*height n/100) := by
  have h := (IslandPortRatioFine.room a).1
  rw [←pow_add]
  have w : 2^(859*height n/1000+(speed n+7))≤(2:ℕ)^(86*height n/100-1) :=
    Nat.pow_le_pow_right (by decide) (by unfold speed;omega)
  apply (Nat.add_le_add_left w _).trans
  rw [←mul_two,←pow_succ,Nat.sub_add_cancel (by omega : 1≤86*height n/100)]
#print axioms game
#print axioms cost
end
end IslandPortRatioQuietAdaptive
