-- Adapts StripPoolDepth.rigid, StripPoolVisit.identify/visits and StripPoolDynamic.levels to a wider band and a sharper odd-count budget.
import StripPoolDynamic
namespace RightDepth
open GuardDualFuture ForestGateFamily GuardDualTable StripPoolAfter StripPoolClock
open StripNearTest StripPreSpan StripPoolCharge FloorVisits CrossScale Clock24 Finset
open StripPoolScale StripPoolVisit StripPoolDynamic Classical
variable {n K x y z v t u r s p q a b l m i j : ℕ} {V W : Finset ℕ}

def width (n : ℕ) := 627*height n/1000 + 1
theorem tiny (a0 : 2^128≤n) (h : b<width n) : 3^b<prec n := by
  have A := (StripPoolRates.room a0).1
  have e : 65*(b/41+1)<height n-(g n-10) := by unfold width at h; unfold g; omega
  change 3^b < 2^(height n-(g n-10))
  calc
    _ ≤ 3^(41*(b/41+1)) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = (3^41)^(b/41+1) := pow_mul ..
    _ ≤ (2^65)^(b/41+1) := Nat.pow_le_pow_left (by decide) _
    _ < _ := by rw [←pow_mul]; exact Nat.pow_lt_pow_right (by decide) e

theorem capacity (a0 : 2^128≤n) (L : Landing (2^height n) x z t) (d : t≤M n) :
    odds x t < 61*width n := by
  by_cases h : t=0
  · subst t; simp [odds,width]
  have e := OddCharge.ordered x t
  unfold OddCharge.base OddCharge.top at e
  rw [L.1] at e
  have q : z<x := L.2.1.trans_lt (L.2.2 0 (by omega))
  have g : 3^odds x t ≤ 2^t := Nat.le_of_mul_le_mul_right
    (e.trans (Nat.mul_le_mul_left _ q.le)) (by omega : 0<x)
  have r : 19*(odds x t/12) ≤ t := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    rw [pow_mul]
    apply le_trans (Nat.pow_le_pow_left (by decide : 2^19≤3^12) _)
    rw [←pow_mul]
    exact (Nat.pow_le_pow_right (by decide) (by omega)).trans g
  obtain ⟨h0,b⟩ := StripPoolRates.room a0
  unfold IslandPortRatioPoolWord.bits IslandPortRatioPoolWord.cut at b
  unfold M at d
  unfold width height
  unfold height at h0 b
  omega
theorem rigid (a0 : 2^128≤n) (Z : z∈shell n)
    (L : Landing (2^height n) x z t) (R : Landing (2^height n) y z u)
    (d : t≤M n) (e : u≤M n) (h : Close (4*prec n) (2^l*x) (2^m*y))
    (p : odds x t≤odds y u) (s : odds y u-odds x t<width n) :
    odds x t=odds y u ∧ t+l=u+m := by
  have v := StripPoolScale.compare a0 Z Z L R d e h
  rw [mul_comm _ z,mul_comm _ z] at v
  exact StripPoolDepth.diff p (tiny a0 s) (cancel (lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp Z).1) v)
theorem levels (a0 : 2^128≤n) (Z : z∈shell n) (h : Narrow n W)
    (g : ∀ a∈V, Hits n W z a) : V.card≤61 := by
  unfold Hits at g
  choose! x t l L p r e using g
  have d (i) (I : i∈V) (j) (J : j∈V) (le : i≤j) (eq : i/width n=j/width n) : i=j := by
    have w : j-i<width n := by
      have m := Nat.mod_add_div i (width n)
      rw [eq] at m
      have := Nat.mod_add_div j (width n)
      have := Nat.mod_lt j (by unfold width;omega : 0<width n)
      omega
    rw [←e i I,←e j J] at le w ⊢
    exact (rigid a0 Z (L i I) (L j J) (p i I) (p j J) (h _ (r i I) _ (r j J)) le w).1
  apply le_trans _ (card_range 61).le
  apply card_le_card_of_injOn (fun i => i/width n)
  · intro i I
    apply mem_range.mpr
    apply (Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).mpr
    rw [←e i I]
    exact capacity a0 (L i I) (p i I)
  intro i I j J eq
  rcases le_total i j with b|b
  · exact d i I j J b eq
  exact (d j J i I b eq.symm).symm

def tag (n x t i : ℕ) := odds (run x i) (t-i)/width n
theorem identify (a0 : 2^128≤n) (Z : z∈shell n) (L : Landing (2^height n) x z t)
    (d : t≤M n) (I : i≤t) (J : j≤t) (p : i≤j)
    (h : Close (4*prec n) (2^l*run x i) (2^m*run x j)) (s : tag n x t i=tag n x t j) :
    2^l*run x i=2^m*run x j := by
  have a := ChargeLanding.splitOdds (run x i) (j-i) (t-j)
  rw [show j-i+(t-j)=t-i by omega,←shifted,Nat.add_sub_of_le p] at a
  have w : odds (run x i) (t-i)-odds (run x j) (t-j)<width n := by
    unfold tag at s
    have b : 0<width n := Nat.succ_pos _
    have e := Nat.mod_add_div (odds (run x i) (t-i)) (width n)
    rw [s] at e
    have := Nat.mod_add_div (odds (run x j) (t-j)) (width n)
    have := Nat.mod_lt (odds (run x i) (t-i)) b
    omega
  obtain ⟨q,r⟩ := rigid a0 Z (suffix L J) (suffix L I) (by omega) (by omega)
    (l:=m) (m:=l) ⟨h.2,h.1⟩ (by omega) w
  have b := evenRun (by omega : odds (run x i) (j-i)=0)
  rw [←shifted,Nat.add_sub_of_le p] at b
  rw [show m=l+(j-i) by omega,pow_add,mul_assoc,b]

theorem visits (a0 : 2^128≤n) (Z : z∈shell n) (L : Landing (2^height n) x z t)
    (d : t≤M n) {V : Finset ℕ} (h : Narrow n V) (v : ∀ y∈V,Visit x t y) : V.card≤61 := by
  unfold StripPoolVisit.Visit at v
  choose! i u l e using v
  apply le_trans _ (card_range 61).le
  apply card_le_card_of_injOn (fun y => tag n x t (i y))
  · intro y hy
    apply mem_range.mpr
    apply (Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).mpr
    exact capacity a0 (suffix L (u y hy)) ((Nat.sub_le ..).trans d)
  intro y Y z Z0 W
  rcases le_total (i y) (i z) with p|p
  · have H := h y Y z Z0
    rw [e y Y,e z Z0] at H ⊢
    exact identify a0 Z L d (u y Y) (u z Z0) p H W
  have H := h z Z0 y Y
  rw [e y Y,e z Z0] at H ⊢
  exact (identify a0 Z L d (u z Z0) (u y Y) p H W.symm).symm
#print axioms levels
#print axioms visits
end RightDepth
