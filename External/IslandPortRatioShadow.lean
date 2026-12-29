-- Lean 4.30.0-rc2. Projection only. Replaced values are not asserted to land.
import IslandPortRatioChoice
namespace IslandPortRatioShadow
open IslandPortRatioChoice IslandPortRatioRect StripGatePixel StripGateBridge
open ForestGateFamily GuardDualTable StripBucketJoint StripTriGraph StripTriStamp Finset Classical
noncomputable section

def swap (i y p : ℕ) := 2^i*(y/2^i)+p
def viewHi (n h y : ℕ) := digit h (precision n) (prefixAt y h)
theorem keep {i n h p : ℕ} (y : ℕ) (b : i≤stop n h) (a : p<2^i) :
    prefixAt (swap i y p) h%2^i=p ∧ viewHi n h (swap i y p)=viewHi n h y := by
  have u : i≤h+1 := b.trans (Nat.sub_le ..)
  have v : swap i y p%2^i=p := by rw [swap,Nat.mul_add_mod,Nat.mod_eq_of_lt a]
  refine ⟨by rw [prefixAt,Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 u),v],?_⟩
  have d : swap i y p/2^i=y/2^i := by
    rw [swap,add_comm,Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),Nat.div_eq_of_lt a,zero_add]
  have j (x : ℕ) : prefixAt x h/2^i=x/2^i%2^(h+1-i) := by
    unfold prefixAt
    rw [show 2^(h+1)=2^i*2^(h+1-i) by rw [← pow_add,Nat.add_sub_of_le u],
      Nat.mod_mul,Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),Nat.div_eq_of_lt
        (Nat.mod_lt _ (Nat.two_pow_pos i)),zero_add]
  change prefixAt _ h/2^stop n h=prefixAt _ h/2^stop n h
  rw [show 2^stop n h=2^i*2^(stop n h-i) by rw [← pow_add,Nat.add_sub_of_le b],
      ← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul,j,j,d]

-- Preserve the two phase residuals with the original timing and landing labels.
variable {n : ℕ}
def stamp (F : Data n) (j : Fin (n+1)) (y : ℕ) : Tag :=
  (timers F j,(green F j-viewHi n (F.h j) y,red F j-viewHi n (F.h j) y),
    (F.z j%radix n,F.v j%radix n))
def project (F : Data n) (j r k : Fin (n+1)) (y : ℕ) : Code :=
  ((stamp F j y,stamp F r y,stamp F k y),viewHi n (F.h r) y)
theorem replace (F : Data n) {j r k : Fin (n+1)} (l : F.h k≤F.h r) (h : F.h r≤F.h j)
    {p : ℕ} (a : p<2^I F k) :
    let y := swap (I F k) F.y p
    prefixAt y (F.h k)%2^I F k=p ∧ prefixAt y (F.h r)%2^I F k=p ∧
    prefixAt y (F.h j)%2^I F k=p ∧ project F j r k y=code F j r k := by
  have g (i : Fin (n+1)) (b : F.h k≤F.h i) := keep (h:=F.h i) (n:=n) F.y
    (by unfold I stop;omega : I F k≤stop n (F.h i)) a
  refine ⟨(g k le_rfl).1,(g r l).1,(g j (l.trans h)).1,?_⟩
  unfold project stamp
  rw [(g k le_rfl).2,(g r l).2,(g j (l.trans h)).2]
  rfl
#print axioms replace
end
end IslandPortRatioShadow
