-- Lean 4.30.0-rc2. After the ordered pair is fixed one may exclude any 2^(.92 B) centres.
import IslandPortRatioLotMask
namespace IslandPortRatioLotOverlap
open IslandPortRatioLot IslandPortRatioOrdered IslandPortRatioLotKeys IslandPortRatioLotMask
open GuardDualTable GuardLinkFan ForestGateFamily Finset Classical GateTest Filter GuardDualSlope
open StripPoolFork StripPoolTrace StripPoolSample StripPoolCharge StripPoolChoice
open StripPoolPacking StripPoolAfter StripNearTest ForestPoolPairs StripPreSpan StripFuzzySpan
open IslandPortRatioPoolMatch IslandPortRatioPalette IslandPortRatioPoolWord
noncomputable section
variable {n : ℕ}
def Paid (P : Sample n) (v : ℕ) := real (asPair P.1 v) ∧ (v,(P.1.D v).i)∈P.2
theorem pair (a : 2^128≤n) {f : ℕ → Sample n} (p : Ordered (countB n) Twin f) :
    ∃ i j v w, i<j ∧ j<countB n ∧ Paid (f i) v ∧ Paid (f j) w ∧
      key (asPair (f i).1 v)=key (asPair (f j).1 w) ∧
      2^(93*height n/100)<(words (asPair (f i).1 v)∩words (asPair (f j).1 w)).card := by
  obtain ⟨x,V,h,m,g,c⟩ := pivots a p
  let D := fun i => asPair (f i).1 (x i)
  obtain ⟨i,t,j,u,b,e⟩ := ForestWordOverlap.overlap V (fun i => words (D i))
    (range (2^bits n)) (N n-1) (2^(93*height n/100))
    (fun i r => supply a (g i r).1) (by rw [card_range];exact ForestWordMass.budget a m)
  rcases lt_or_gt_of_ne b with s|s
  · exact ⟨i,j,x i,x j,s,mem_range.mp (h u),g i t,g j u,c i t j u,e⟩
  rw [inter_comm] at e
  exact ⟨j,i,x j,x i,s,mem_range.mp (h t),g j u,g i t,c j u i t,e⟩

theorem drop {P : Pair n} {Z : Finset ℕ} (a : 2^128≤n) (p : real P)
    (b : Z.card≤2^(92*height n/100)) :
    (hit P Z).card≤2^(93*height n/100-1) := by
  have h : 1000*(20*(n+2)+100)≤height n := by
    rw [height,Nat.le_div_iff_mul_le (by decide : 0<10)]
    have l : 1000≤n := by omega
    clear a
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le l
    ring_nf;omega
  have u : (n+1)*2≤2^(n+2) := by rw [pow_succ];exact Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
  apply (countHit p Z).trans
  apply (Nat.mul_le_mul u (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ b))).trans
  unfold factor speed tol g
  rw [←pow_add, mul_comm 2 (2^_),←pow_succ,←pow_add,←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem many {P Q : Pair n} (a : 2^128≤n) (p : real P) (q : real Q) (t : key P=key Q)
    (h : 2^(93*height n/100)<(words P∩words Q).card)
    (Z : Finset ℕ) (b : Z.card≤2^(92*height n/100)) :
    ∃ E⊆words P∩words Q, 2^(93*height n/100-1)<E.card ∧
    ∀ e∈E,∃ x∈rows P,∃ y∈rows Q,word (atRow P x)=e ∧ word (atRow Q y)=e ∧
      ∀ j c,out (atRow P x) j c=out (atRow Q y) j c ∧
        ∀ z∈Z,z∈shell n → Strong n z (out (atRow P x) j c) := by
  refine ⟨(words P∩words Q) \ hit P Z,sdiff_subset,?_,?_⟩
  · have u := card_le_card_sdiff_add_card (s:=words P∩words Q) (t:=hit P Z)
    have r := drop a p b
    have m := (StripPreSpan.size a (p.1.1.2 0).1).1
    rw [show 93*height n/100=93*height n/100-1+1 by omega,pow_succ] at h
    omega
  intro e r
  obtain ⟨u,o⟩ := mem_sdiff.mp r
  obtain ⟨l,k⟩ := mem_inter.mp u
  obtain ⟨x,m,f⟩ := mem_image.mp l
  obtain ⟨y,w,g0⟩ := mem_image.mp k
  refine ⟨x,m,y,w,f,g0,?_⟩
  intro j c
  have s := same a p q t m w (f.trans g0.symm) j
  have z : word (atRow P x)∉hit P Z := by rwa [f]
  exact ⟨by cases c;exact s.1;exact s.2,fun _ v r0 => IslandPortRatioLotMask.clear a p m z j c v r0⟩
#print axioms pair
#print axioms many
end
end IslandPortRatioLotOverlap
