-- Lean 4.30.0-rc2. Arbitrary odd depth, one actual path per hidden word, at most five shells.
import StripPoolExtend
namespace StripPoolBandCheck
open GuardDualFuture ForestGateFamily GuardDualTable StripPoolAfter StripPoolClock
open StripNearTest StripPreSpan StripPoolCharge FloorVisits CrossScale Clock24 Finset
open GuardLinkTopWindow ForestLateList StripFuzzySpan StripPoolSample
noncomputable section
variable {n x y z v t u r s p q l m a b : ℕ}
open StripPoolLoss StripPoolShield StripPoolPhase StripPoolLong Classical
open StripPoolExtend StripPoolWords
open ForestPoolPairs ForestHiddenPrefix StripPoolBlind GuardDualSlope IslandPortRatioPoolWord
open IslandPortRatioAbsoluteHit IslandPortRatioAbsoluteApart StripPoolShieldJoint
variable {W E V : Finset ℕ} {X Z D : ℕ → ℕ} {f : ℕ → Sample n} {r0 : ℕ → ℕ → ℕ} {A : ℕ}
theorem possible (a : 2^128≤n) {F : Data n} (o : Ok F) (j) (b : Bool) :
    out F j b%3≠0 := by
  have h := (StripPoolRates.room a).1
  obtain ⟨_,w⟩ := IslandPortRatioAbsoluteLayers.all (q:=1) a o j b (by
    unfold IslandPortRatioAbsoluteLayers.levels;omega)
  obtain ⟨x,t,L,_,c,_⟩ := (mem_filter.mp w).2
  rw [←L.1]
  exact IslandPortRatioProduct.unit _ _ (by omega)

theorem ready (a : 2^128≤n) (s : z∈shell n) :
    2≤z ∧ 2^height n < 2*z ∧ 4*GuardLinkTopWindow.K n+1≤z := by
  have h := (StripPoolRates.room a).1
  have lo := (mem_Ioc.mp s).1
  have p := Nat.two_pow_pos (height n-1)
  have k : 4*GuardLinkTopWindow.K n≤2^(height n-1) := by
    unfold GuardLinkTopWindow.K StripPreSpan.g
    rw [show (4:ℕ)=2^2 by decide,←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have r : 2^height n=2*2^(height n-1) := by rw [←pow_succ',Nat.sub_add_cancel (by omega)]
  omega

theorem bounds (a : 2^128≤n) (s : z∈shell n) (h : RealPath n z A x t) :
    2^(4*A+(height n-1))≤3^A*x ∧ 3^A*x≤2^(4*A+height n+3) ∧ cheap n x (4*A+t) := by
  obtain ⟨d,_,_,L,E,G,U⟩ := h
  obtain ⟨e,m,k⟩ := ready a s
  refine ⟨?_,?_,?_⟩
  · rw [pow_add]
    apply le_trans _ ((Nat.le_add_right ..).trans G)
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega))
      (by have := (mem_Ioc.mp s).1;omega)
  · apply (GuardPackSpace.line L E).1.trans
    apply (Nat.mul_le_mul_left _ (mem_Ioc.mp s).2).trans
    rw [←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  apply le_trans _ (U.trans (sub_le_self _ (by positivity)))
  have u := (StripPoolDefect.bound L (by omega)).1
  have v := (StripPoolDefect.bound L (by omega)).2.1
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast k) (u.trans v)

theorem family (a : 2^128≤n) (p : ∀ i∈E,real (F f i)) (c : Protected f E W 0)
    (g : ∀ x∈W,RowsAt f x E (r0 x)) (b : V⊆W)
    (m : ∀ x∈V,Realized f r0 E x (Z x)) (A : ℕ) (aa : 0<A) :
    ∃ X D : ℕ → ℕ,
      (∀ i∈V, RealPath n (Z i) A (X i) (D i) ∧
        2^(4*A+(height n-1))≤3^A*X i ∧ 3^A*X i≤2^(4*A+height n+3) ∧ cheap n (X i) (4*A+D i)) ∧
      (∀ i∈V,∀ j∈V,i≠j → ∀ l m : ℕ,¬Close (4*GuardLinkTopWindow.K n) (2^l*X i) (2^m*X j)) ∧
      ∑ i∈V,(1:ℝ)/(X i:ℝ) ≤ 2/2^A := by
  obtain ⟨z,h⟩ := data a p c g b m
  have w (i) (I : i∈V) : Z i%3≠0 := by
    obtain ⟨j,J,l,b0,o⟩ := m i I
    rw [←o]
    exact possible a (info (p j J) ((g i (b I)).1 j J).1 l).1 l b0
  have pick (i) (I : i∈V) := construct (ready a (z i I)).1 (ready a (z i I)).2.1
      (mem_Ioc.mp (z i I)).2 (w i I) A
  choose! X D r using pick
  have e (i) (I : i∈V) := bounds a (z i I) (r i I)
  refine ⟨X,D,fun i I => ⟨r i I,e i I⟩,?_,?_⟩
  · intro i I j J ne l l' q
    obtain ⟨_,_,_,L,E,_⟩ := r i I
    obtain ⟨_,_,_,R,H,_⟩ := r j J
    exact deny (p:=0) (q:=0) (l:=l) (m:=l') (h i I j J ne) L R (by omega) (by omega)
      (e i I).2.2 (e j J).2.2 (by simpa only [shiftedClose,pow_zero,one_mul] using q)
  have k : 1<GuardLinkTopWindow.K n := by
    have := (StripPoolRates.room a).1
    unfold GuardLinkTopWindow.K StripPreSpan.g
    exact one_lt_pow₀ (by decide) (by omega)
  have v := ForestOrbitPack.pack (b:=0) V Z z h (Nat.zero_le _) (by simpa using k)
  simp only [zero_add,mul_one] at v
  have t : V.card≤2^height n := v.trans (Nat.pow_le_pow_right (by decide) (Nat.sub_le ..))
  apply le_trans (b:=∑ _i∈V,(2:ℝ)/(2^A*2^height n))
  · apply sum_le_sum
    intro i I
    have l := grow (ready a (z i I)).1 aa (r i I).2.2.2.2.2.1
    have q : 2^A*2^height n≤2*X i := by
      linarith only [l,Nat.mul_le_mul_left (2^A) (ready a (z i I)).2.1.le]
    have zi : 0<Z i := lt_of_lt_of_le (by decide : 0<2) (ready a (z i I)).1
    have pos : 0<X i := lt_of_lt_of_le (by positivity) l
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact_mod_cast q
  rw [sum_const,nsmul_eq_mul,←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  have u : (V.card:ℝ)≤2^height n := by exact_mod_cast t
  linarith only [mul_le_mul_of_nonneg_right u (by positivity : (0:ℝ)≤2^A)]
#print axioms bounds
#print axioms family
end
end StripPoolBandCheck
