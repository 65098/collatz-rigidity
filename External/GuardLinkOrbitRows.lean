-- Lean 4.30.0-rc2. Any one genuine suffix per word, including adaptive table and arm choices.
import GuardLinkOrbitBits
namespace GuardLinkOrbitRows
open ForestGateFamily GuardDualTable StripPoolAfter CrossScale Clock24 Finset Classical
open StripPoolShieldJoint ForestPoolPairs ForestHiddenPrefix StripPoolSample StripPoolBlind
open GuardDualSlope IslandPortRatioPoolWord IslandPortRatioFineJoint GuardLinkOrbitBits GuardLinkOrbitTail
noncomputable section
variable {n j : ℕ} {f : ℕ → Sample n} {E W U : Finset ℕ} {r : ℕ → ℕ → ℕ}

def Reads (D : GuardDualTable.Data n) (l : Fin (n+1)) (b : Bool) (j w : ℕ) :=
  ∃ i d,i+d=GuardLinkFlowReal.clock D l b ∧
    odds (run (GuardLinkFlowReal.source D l b) i) d=492*j ∧
    slice n j (run (GuardLinkFlowReal.source D l b) i) d=w

theorem existsRead (a : 2^128≤n) (s : GuardLinkOrbitBits.Valid n j)
    {D : GuardDualTable.Data n} (h : Ok D) (l : Fin (n+1)) (b : Bool) :
    ∃ w,Reads D l b j w := by
  have := s.2
  obtain ⟨i,d,e,t⟩ := realTail a h l b (show 492*j≤2*height n by omega)
  exact ⟨_,i,d,e,t.2,rfl⟩

theorem parse (a : 2^128≤n) {D : GuardDualTable.Data n} (h : Ok D)
    {l : Fin (n+1)} {b : Bool} {w : ℕ} (e : Reads D l b j w) :
    ∃ x d,Tail n (492*j) x (out D l b) d ∧ slice n j x d=w := by
  obtain ⟨i,d,m,o,t⟩ := e
  have L := (GuardLinkFlowReal.data a h l b).2.1
  rw [←m] at L
  refine ⟨_,d,⟨⟨?_,L.2.1,?_⟩,o⟩,t⟩
  · rw [←shifted];exact L.1
  intro v V
  rw [←shifted];exact L.2.2 _ (by omega)

def Covers (f : ℕ → Sample n) (E W : Finset ℕ) (r : ℕ → ℕ → ℕ) (j : ℕ) (U : Finset ℕ) :=
  ∀ x∈W,∃ m∈E,∃ l b,∃ w∈U,Reads (atRow (F f m) (r x m)) l b j w

theorem count (a : 2^128≤n) (s : GuardLinkOrbitBits.Valid n j)
    (p : ∀ i∈E,real (F f i)) (c : Protected f E W 0) (g : ∀ x∈W,RowsAt f x E (r x))
    (u : Covers f E W r j U) : W.card≤U.card*2^extra n j := by
  unfold Covers at u
  choose! m M l b w H R using u
  let Z := fun x => out (atRow (F f (m x)) (r x (m x))) (l x) (b x)
  have Ex (x) (X : x∈W) : ∃ y d,Tail n (492*j) y (Z x) d ∧ slice n j y d=w x :=
    parse a (info (p _ (M x X)) ((g x X).1 _ (M x X)).1 (l x)).1 (R x X)
  choose! Y D L B using Ex
  have h (x) (X : x∈W) (y) (T : y∈W) (ne : x≠y) : Strong n (Z x) (Z y) := by
    have i := (g x X).1 _ (M x X)
    have v := (g y T).1 _ (M y T)
    exact ((c x X y T ne _ (M x X) _ (M y T) _ i.1 _ v.1 i.2.1 v.2.1 (l x) (b x)).1 (l y) (b y)).1
  apply (GuardLinkOrbitBits.budget a s L h).trans
  apply Nat.mul_le_mul_right
  apply card_le_card
  intro t T
  obtain ⟨x,X,rfl⟩ := mem_image.mp T
  rw [B x X]
  exact H x X

theorem needed (a : 2^128≤n) (s : GuardLinkOrbitBits.Valid n j)
    (p : ∀ i∈E,real (F f i)) (c : Protected f E W 0) (g : ∀ x∈W,RowsAt f x E (r x))
    (big : 2^(87*height n/100)<W.card) (u : Covers f E W r j U) :
    2^(786*height n/1000-782)<U.card ∧
    (j=height n/780 → 2^(868*height n/1000-782)<U.card) := by
  have b := big.trans_le (count a s p c g u)
  have := (StripPoolRates.room a).1
  obtain ⟨v,t⟩ := s
  constructor
  · apply lt_of_mul_lt_mul_right _ (Nat.zero_le (2^extra n j))
    rw [←pow_add]
    exact (Nat.pow_le_pow_right (by decide : 0<2) (by unfold GuardLinkOrbitBits.extra;omega)).trans_lt b
  intro e
  apply lt_of_mul_lt_mul_right _ (Nat.zero_le (2^extra n j))
  rw [←pow_add]
  exact (Nat.pow_le_pow_right (by decide : 0<2) (by unfold GuardLinkOrbitBits.extra;omega)).trans_lt b
#print axioms existsRead
#print axioms needed
end
end GuardLinkOrbitRows
