-- Lean 4.30.0-rc2. Apply the off-centre inverse construction to all columns of a history bundle.
import StripPoolBandCheck
import IslandPortRatioLotDual
namespace StripPoolBandLot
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

open StripPoolBandCheck IslandPortRatioLotDual
theorem family {O : ℕ → Data n} (a : 2^128≤n) (H : Bundle f V O)
    (j : ℕ → Fin (n+1)) (b : ℕ → Bool) (A : ℕ) (aa : 0<A) :
    let Z := fun i => out (O i) (j i) (b i)
    ∃ X D : ℕ → ℕ,
      (∀ i∈V, RealPath n (Z i) A (X i) (D i) ∧
        2^(4*A+(height n-1))≤3^A*X i ∧ 3^A*X i≤2^(4*A+height n+3) ∧ cheap n (X i) (4*A+D i)) ∧
      (∀ i∈V,∀ j∈V,i≠j → ∀ l m : ℕ,¬Close (4*GuardLinkTopWindow.K n) (2^l*X i) (2^m*X j)) ∧
      ∑ i∈V,(1:ℝ)/(X i:ℝ) ≤ 2/2^A := by
  intro Z
  have z (i) (I : i∈V) : Z i∈shell n := by
    obtain ⟨_,_,_,g⟩ := (H.2.1 i I).2.2
    exact (g (j i) (b i)).2
  have h (i) (I : i∈V) (k) (K : k∈V) (ne : i≠k) : Shield n (Z i) (Z k) :=
    H.2.2 i I k K ne (j i) (b i) (j k) (b k)
  have w (i) (I : i∈V) : Z i%3≠0 := possible a (H.2.1 i I).2.1 (j i) (b i)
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

theorem chooseBin (S : Finset ℕ) (L : ℕ → ℕ) (U : Finset ℕ) (u : U.Nonempty)
    (b : ∀ i∈S,L i∈U) :
    ∃ j∈U,S.card≤U.card*(S.filter (fun i => L i=j)).card := by
  let R := fun j => (S.filter (fun i => L i=j)).card
  obtain ⟨k,g,m⟩ := exists_max_image U R u
  have h : ∑ j∈U,R j=S.card := by
    simpa [R] using (Finset.sum_fiberwise_of_maps_to (g:=L) (t:=U) b (fun _ => (1:ℕ)))
  refine ⟨k,g,?_⟩
  simpa only [h,smul_eq_mul] using sum_le_card_nsmul U R (R k) m

theorem sameShell (a : 2^128≤n) (ne : V.Nonempty)
    (s : ∀ i∈V,Z i∈shell n) (h : ∀ i∈V,RealPath n (Z i) A (X i) (D i)) :
    ∃ d≤3,∃ r,∃ W⊆V,V.card≤8*W.card ∧ ∀ i∈W,D i=d ∧ 2^r≤X i ∧ X i<2^(r+1) := by
  obtain ⟨d,u,v⟩ := chooseBin V D (range 4) (by simp) (fun i I => mem_range.mpr (Nat.lt_succ_of_le (h i I).1))
  rw [card_range] at v
  let S := V.filter fun i => D i=d
  have e : S.Nonempty := card_pos.mp (by have := card_pos.mpr ne;change V.card≤4*S.card at v;omega)
  obtain ⟨i,I,l⟩ := exists_min_image S X e
  have size (k) (Y : k∈S) : 2^(4*A+d)*2^(height n-1)≤3^A*X k ∧ 3^A*X k≤2^(4*A+d)*2^height n := by
    obtain ⟨U,E⟩ := mem_filter.mp Y
    obtain ⟨_,_,_,L,H,G,_⟩ := h k U
    rw [E] at G L H
    have g := mem_Ioc.mp (s k U)
    exact ⟨(Nat.mul_le_mul_left _ (by omega : 2^(height n-1)≤Z k-1)).trans
      ((Nat.le_add_right ..).trans G),(GuardPackSpace.line L H).1.trans (Nat.mul_le_mul_left _ g.2)⟩
  let r := Nat.log 2 (X i)
  have p : 0<X i := by
    have q := (size i I).1
    by_contra! m
    rw [Nat.eq_zero_of_le_zero m,mul_zero] at q
    exact (by positivity : 0<2^(4*A+d)*2^(height n-1)).not_ge q
  have lower : 2^r≤X i := Nat.pow_log_le_self 2 p.ne'
  have upper : X i<2^(r+1) := Nat.lt_pow_succ_log_self (by decide) _
  let tag := fun k => if X k<2^(r+1) then r else r+1
  obtain ⟨t,T,w⟩ := chooseBin S tag {r,r+1} (by simp) (by intro k _;unfold tag;split <;>simp)
  have c : ({r,r+1} : Finset ℕ).card=2 := by simp
  rw [c] at w
  refine ⟨d,Nat.le_of_lt_succ (mem_range.mp u),t,_,(filter_subset ..).trans (filter_subset ..),
    v.trans ((Nat.mul_le_mul_left _ w).trans_eq (by ring)),?_⟩
  intro k K
  obtain ⟨Y,rfl⟩ := mem_filter.mp K
  refine ⟨(mem_filter.mp Y).2,?_⟩
  unfold tag
  split
  next b => exact ⟨lower.trans (l k Y),b⟩
  next b =>
    have q : X k≤2*X i := by
      have := (StripPoolRates.room a).1
      have t0 : 2^height n=2*2^(height n-1) := by rw [←pow_succ',Nat.sub_add_cancel (by omega)]
      have k0 := (size k Y).2
      rw [t0] at k0
      apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<3^A)
      linarith only [k0,(size i I).1]
    exact ⟨le_of_not_gt b,by rw [pow_succ];omega⟩
#print axioms family
#print axioms sameShell
end
end StripPoolBandLot
