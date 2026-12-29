-- Lean 4.30.0-rc2. One label (word, odd count) per wide window at common clock.
import IslandPortRatioAbsoluteJoint
import GuardLinkTopSlots
import IslandPortRatioProduct
namespace IslandPortRatioAbsoluteStripe
open GuardDualFuture ForestGateFamily GuardDualTable StripPoolAfter StripPoolClock
open StripNearTest StripPoolDynamic StripPoolVisit FloorVisits CrossScale Clock24 Finset Classical
open IslandPortRatioAbsoluteWindow ForestPoolPairs ForestHiddenPrefix StripPoolSample StripPoolBlind
open GuardDualSlope IslandPortRatioPoolWord IslandPortRatioFineJoint IslandPortRatioAbsoluteHit
open IslandPortRatioAbsoluteCloud IslandPortRatioAbsoluteLayers IslandPortRatioAbsoluteApart
open GuardLinkTopPair
noncomputable section
variable {n k x y z v q w : ℕ} {f : ℕ → Sample n} {r : ℕ → ℕ → ℕ} {E W : Finset ℕ}
theorem label (a : 2^128≤n) (p : ∀ j∈E, real (F f j))
    (g : ∀ x∈W,RowsAt f x E (r x)) (c : Complex f E W k)
    (X : x∈W) (Y : y∈W) {s t : ℕ} (h : covers f r E x q s) (d : covers f r E y w t)
    (l : Close (GuardLinkTopWindow.K n) s t) : x=y ∧ q=w := by
  obtain ⟨z,m,b⟩ := h
  obtain ⟨v,j,u⟩ := d
  have Z := shellOf a p g X m
  have V := shellOf a p g Y j
  obtain ⟨s,i,L,b0,e,rfl⟩ := (mem_filter.mp b).2
  obtain ⟨t,o,R,u0,e',rfl⟩ := (mem_filter.mp u).2
  have eq : i+(M n-i)=o+(M n-o) := by omega
  constructor
  · by_contra ne
    apply noTime a _ Z V L R b0 u0 l eq
    obtain ⟨i,I,r0,b0,rfl⟩ := m
    obtain ⟨a,A,k,r1,rfl⟩ := j
    have u := (g x X).1 i I
    have d0 := (g y Y).1 a A
    exact (c x X y Y ne i I a A _ u.1 _ d0.1 u.2.1 d0.2.1 r0 b0).1 k r1
  rw [←e,←e']
  exact le_antisymm (timeOrder a V R L u0 (l:=M n-o) (m:=M n-i) ⟨l.2,l.1⟩ eq.le)
    (timeOrder a Z L R b0 l eq.ge)
theorem unitTail {t : ℕ} (p : Landing (2^height n) x z t) (m : t≤M n) (s : q<odds x t) :
    ∃ u∈win n z q, ¬ 3 ∣ u := by
  obtain ⟨i,b,e,w⟩ := tail p m s.le
  have h := IslandPortRatioAbsoluteLayers.add x i (t-i)
  rw [Nat.add_sub_of_le b] at h
  refine ⟨_,w,fun d => ?_⟩
  rcases Nat.prime_three.dvd_mul.mp d with r|r
  · exact (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow r)
  exact IslandPortRatioProduct.unit x i (by omega) (Nat.mod_eq_zero_of_dvd r)
theorem distinct {u v : ℕ} (h : q<w) (s : ¬3 ∣ u) : 3^q*u≠3^w*v := by
  intro e
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_lt h
  rw [Nat.add_assoc,pow_add, mul_assoc] at e
  have a : u=3^(d+1)*v := Nat.eq_of_mul_eq_mul_left (by positivity : 0<3^q) e
  rw [a] at s
  exact s (dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _)
#print axioms label
#print axioms unitTail
#print axioms distinct
end
end IslandPortRatioAbsoluteStripe
