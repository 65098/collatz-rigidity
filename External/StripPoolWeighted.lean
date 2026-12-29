-- Lean 4.30.0-rc2. No independence, disjointness or uniformity of the columns is assumed.
import StripPoolFlow
namespace StripPoolWeighted
open GuardDualFuture ForestGateFamily GuardDualTable StripPoolAfter StripPoolClock
open StripNearTest StripPreSpan StripPoolCharge FloorVisits CrossScale Clock24 Finset
open GuardLinkTopWindow ForestLateList StripFuzzySpan StripPoolSample
noncomputable section
variable {n x y z v t u r s p q l m a b : ℕ}
open StripPoolLoss StripPoolShield StripPoolPhase StripPoolLong Classical
open StripPoolQuadratic StripPoolWindows StripPoolShieldJoint
open ForestPoolPairs ForestHiddenPrefix StripPoolBlind GuardDualSlope IslandPortRatioPoolWord
open IslandPortRatioAbsoluteHit IslandPortRatioAbsoluteApart
variable {W E V U : Finset ℕ} {X Z T P J F0 : ℕ → ℕ} {f : ℕ → Sample n} {r0 : ℕ → ℕ → ℕ}


open StripPoolFlow
variable {w : ℕ → ℕ → ℝ} {M0 : ℝ} {C : ℕ → Finset ℕ} {D : ℕ → ℕ}
def fine (n : ℕ) (S : Finset ℕ) :=
  ∀ x∈S,∀ y∈S,Close (4*GuardLinkTopWindow.K n) x y
def arc (f : ℕ → Sample n) (r0 : ℕ → ℕ → ℕ) (E : Finset ℕ)
    (S : Finset ℕ) (d i : ℕ) :=
  ∃ z x t l : ℕ, Realized f r0 E i z ∧ Landing (2^height n) x z t ∧
    odds x t≤2^(3*height n) ∧ d≤odds x t ∧ odds x t≤d+depth n ∧ 2^l*x∈S

theorem bound (a : 2^128≤n) (p : ∀ i∈E,real (F f i)) (c : Protected f E W 0)
    (g : ∀ x∈W,RowsAt f x E (r0 x)) (b : V⊆W)
    (h : ∀ i∈V,∀ j∈U,0≤w i j) (pos : ∀ i∈V,0<row U w i)
    (cap : ∀ i∈V,row U w i ≤ M0)
    (sz : ∀ j∈U,fine n (C j))
    (r : ∀ i∈V,∀ j∈U,0<w i j → arc f r0 E (C j) (D j) i) :
    ∑ j∈U,(loadV V w j)^2 ≤ (2:ℝ)^(996*height n/1000)*M0^2 := by
  apply energy h pos cap
  intro F0 d
  have t (i) (I : i∈V) := r i I _ (d i I).1 (d i I).2
  unfold arc at t
  choose! Z X T J m L H lo hi u using t
  have align (v) (k : v∈U) : Aligned n (cell V F0 v) X T (fun _ => 0) J := by
    intro i I j G _
    obtain ⟨i0,i1⟩ := mem_filter.mp I
    obtain ⟨j0,j1⟩ := mem_filter.mp G
    have l := lo i i0
    have q := hi j j0
    rw [i1] at l
    rw [j1] at q
    have X1 := u i i0
    have X2 := u j j0
    rw [i1] at X1
    rw [j1] at X2
    exact ⟨by dsimp;omega,by simpa only [shiftedClose,pow_zero,one_mul] using sz v k _ X1 _ X2⟩
  exact_mod_cast (StripPoolWords.slots a p c g b m L H (fun i v => (d i v).1) align).1

theorem total (a : 2^128≤n) (p : ∀ i∈E,real (F f i)) (c : Protected f E W 0)
    (g : ∀ x∈W,RowsAt f x E (r0 x)) (b : V⊆W)
    (h : ∀ i∈V,∀ j∈U,0≤w i j) (pos : ∀ i∈V,0<row U w i)
    (cap : ∀ i∈V,row U w i ≤ M0)
    (sz : ∀ j∈U,fine n (C j))
    (r : ∀ i∈V,∀ j∈U,0<w i j → arc f r0 E (C j) (D j) i) :
    (∑ i∈V,row U w i)^2 ≤ (U.card:ℝ)*((2:ℝ)^(996*height n/1000)*M0^2) := by
  have e : ∑ i∈V,row U w i=∑ j∈U,loadV V w j := sum_comm
  rw [e]
  exact sq_sum_le_card_mul_sum_sq.trans (mul_le_mul_of_nonneg_left
    (bound a p c g b h pos cap sz r) (Nat.cast_nonneg _))
#print axioms bound
#print axioms total
end
end StripPoolWeighted
