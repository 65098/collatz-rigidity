-- Lean 4.30.0-rc2. Common entire nonpivot rows and mutually distant pivots.
import IslandPortRatioPoolWord
namespace IslandPortRatioPoolJoint
open ForestGateFamily ForestGateUniversal ForestPoolPairs GuardLinkFan GuardDualTable
open StripFuzzySpan StripPreSpan StripGateClock Finset Classical Filter GateTest
open IslandPortRatioPalette IslandPortRatioPoolRange IslandPortRatioPoolMatch IslandPortRatioPoolWord
noncomputable section
variable {n : ℕ}
theorem chooseRows (a : 2^128≤n) {f : ℕ → Pair n} {V : Finset ℕ}
    (h : 2^(98*height n/100)<V.card) (p : ∀ i∈V,real (f i)) {m : ℕ} (l : m≤24) :
    ∃ E : Finset ℕ, E.card=m ∧ ∃ W⊆V, 2^((98-4*m)*height n/100)<W.card ∧
      ∀ i∈W,E⊆words (f i) := by
  have z := slack a
  have H : 10000≤height n := by
    have u := Nat.le_self_pow (by decide : 6≠0) (n+1)
    unfold height;omega
  have r : 2^(97*height n/100-1)≤N n-1 := by
    have q := Nat.two_pow_pos (97*height n/100-1)
    unfold N
    conv_rhs => rw [show 97*height n/100=97*height n/100-1+1 by omega,pow_succ]
    omega
  have e : m*2≤N n-1 := by
    have := Nat.pow_le_pow_right (by decide : 0<2) (show 6≤97*height n/100-1 by omega)
    omega
  let t := 4*height n/100-1
  have b : (range (2^bits n)).card≤2^t*(N n-1) := by
    rw [card_range]
    apply le_trans _ (Nat.mul_le_mul_left _ r)
    rw [←pow_add]
    apply Nat.pow_le_pow_right (by decide)
    have c : bits n≤height n+((n+2)^6-(n+1)^6)+1 := by unfold bits cut;omega
    unfold g at z
    unfold t;omega
  obtain ⟨E,_,u,W,d,q,s⟩ := ForestCommonMany.many V _ (fun i => words (f i)) _ _ m
    ((Nat.two_pow_pos _).trans h) e ((Nat.two_pow_pos _).trans_le r) b (fun i v => supply a (p i v))
  refine ⟨E,u,W,d,?_,s⟩
  by_contra! o
  have y : (98-4*m)*height n/100 + m*(t+1)≤98*height n/100 := by
    rw [Nat.le_div_iff_mul_le (by decide : 0<100),add_mul,mul_assoc m]
    apply le_trans (Nat.add_le_add (Nat.div_mul_le_self _ 100)
      (Nat.mul_le_mul_left m (show (t+1)*100≤4*height n by unfold t;omega)))
    rw [← mul_assoc,← add_mul,show 98-4*m+m*4=98 by omega]
  have h0 := (h.trans_le q).trans_le (Nat.mul_le_mul_right _ o)
  rw [←pow_add] at h0
  exact h0.not_ge (Nat.pow_le_pow_right (by decide) y)

def alignment (f : ℕ → Pair n) (W : Finset ℕ) (m : ℕ) :=
  ∃ E : Finset ℕ, E.card=m ∧ ∃ i : ℕ → ℕ → ℕ,
    (∀ x∈W,Set.InjOn (i x) E ∧ ∀ y∈E,i x y∈rows (f x)) ∧
    ∀ x∈W,∀ z∈W,∀ y∈E,∀ j,
      (atRow (f x) (i x y)).z j=(atRow (f z) (i z y)).z j ∧
      (atRow (f x) (i x y)).v j=(atRow (f z) (i z y)).v j

theorem forced (bad : ∃ x,0<x ∧ ¬Converges x) :
    ∃ᶠ n in atTop, ∀ m≤24, ∃ (f : ℕ → Pair n) (W : Finset ℕ),
      2^((98-4*m)*height n/100)<W.card ∧ (∀ i∈W,real (f i)) ∧
      alignment f W m ∧ ∀ i∈W,∀ j∈W,i≠j →
        key (f i)=key (f j) ∧ ¬Around (f i).v (f j).v (tol n) ∧
        ∀ K h, InBlock K n → InBlock h n →
          16*(2:ℤ)^(h-K)+2 < |((f i).v:ℤ)-(f j).v| ∧
          ∀ s, |((f i).v:ℤ)-(f j).v|<(2:ℤ)^(s+1) → h-K+gap ((n+2)^6)+10≤s := by
  apply ((IslandPortRatioPoolMatch.forced bad).and_eventually (eventually_ge_atTop (2^128))).mono
  rintro n ⟨⟨f,V,h,p,t⟩,a⟩ m b
  obtain ⟨E,u,W,q,w,d⟩ := chooseRows a h p b
  refine ⟨f,W,w,fun i c => p i (q c),?_,fun i c j g => t i (q c) j (q g)⟩
  have r : ∀ x∈W,∀ y∈E,∃ i∈rows (f x),word (atRow (f x) i)=y :=
    fun x c _ g => mem_image.mp (d x c g)
  choose! i s e using r
  refine ⟨E,u,i,?_,?_⟩
  · intro x g
    refine ⟨?_,s x g⟩
    intro v o z l h0
    exact (e x g v o).symm.trans ((congrArg (fun j => word (atRow (f x) j)) h0).trans (e x g z l))
  intro x c z g y o j
  have k : key (f x)=key (f z) := by
    by_cases v : x=z
    · rw [v]
    exact (t x (q c) z (q g) v).1
  exact same a (p x (q c)) (p z (q g)) k (s x c y o) (s z g y o) ((e x c y o).trans (e z g y o).symm) j
#print axioms forced
end
end IslandPortRatioPoolJoint
