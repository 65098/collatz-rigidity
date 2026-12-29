-- Lean 4.30.0-rc2. The existing halo screens every pair of real inverse suffixes.
import StripPoolPhase
namespace StripPoolShield
open GuardDualFuture ForestGateFamily GuardDualTable StripPoolAfter StripPoolClock
open StripNearTest StripPreSpan StripPoolCharge FloorVisits CrossScale Clock24 Finset
open GuardLinkTopWindow ForestLateList StripFuzzySpan StripPoolSample
noncomputable section
variable {n x y z v t u r s p q l m a b : ℕ}
open StripPoolPhase IslandPortRatioLotMask
def Shield (n z v : ℕ) := Strong n z v ∧
  ∀ x t y u, Landing (2^height n) x z t → Landing (2^height n) y v u →
  t≤M n → u≤M n → ∀ p≤depth n,∀ q≤depth n,∀ l m : ℕ,
  ¬Close (GuardLinkTopWindow.K n) (3^p*(2^l*x)) (3^q*(2^m*y))

theorem symm (h : Shield n z v) : Shield n v z := by
  refine ⟨StripPoolAfter.symm h.1,?_⟩
  intro x t y u R L c b p P q Q l m h0
  exact h.2 y u x t L R b c q Q p P m l ⟨h0.2,h0.1⟩

theorem small (a0 : 2^128≤n) (g : p≤depth n+M n) (h : q≤depth n+M n)
    (w : A p l ≤ 8*A q m) (e : l=0 ∨ m=0) : A p l∈list (horizon n) := by
  have c := (slack a0).1
  have b : l≤horizon n := by
    rcases e with e|e
    · omega
    have v : 2^l≤2^(3+2*q) := by
      apply (Nat.le_mul_of_pos_left _ (by positivity : 0<3^p)).trans
      apply w.trans
      rw [e,pow_add,pow_mul]
      simp only [A,pow_zero,mul_one]
      exact Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left (by decide : 3≤2^2) _)
    have := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp v
    omega
  exact mem_image.mpr ⟨(p,l),mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩,rfl⟩

theorem cover (a0 : 2^128≤n) (Z : z∈shell n) (V : v∈shell n)
    (L : Landing (2^height n) x z t) (R : Landing (2^height n) y v u)
    (b0 : t≤M n) (c0 : u≤M n) (P : p≤depth n) (Q : q≤depth n)
    (h : Close (GuardLinkTopWindow.K n) (3^p*(2^l*x)) (3^q*(2^m*y))) :
    ∃ c∈nums (horizon n),normal n z c∈shell n ∧ Around (normal n z c) v (tol n-1) := by
  let D := min (t+l) (u+m)
  let α := A (p+odds y u) (t+l-D)
  let β := A (q+odds x t) (u+m-D)
  have o : t+l-D=0 ∨ u+m-D=0 := by unfold D;omega
  have g : test n α β z v := remove (oriented L R h b0) (min_le_left ..) (min_le_right ..)
  have h' : Close (GuardLinkTopWindow.K n) (3^q*(2^m*y)) (3^p*(2^l*x)) := ⟨h.2,h.1⟩
  have f : test n β α v z := remove (oriented R L h' c0) (min_le_right ..) (min_le_left ..)
  obtain ⟨u0,j,k⟩ := StripPoolPhase.strip a0 Z V g f
  have v0 := (StripPoolPhase.strip a0 V Z f g).1
  have g1 := Nat.add_le_add P ((ForestGateFiber.oddCount y u).trans c0)
  have g2 := Nat.add_le_add Q ((ForestGateFiber.oddCount x t).trans b0)
  obtain ⟨c,f0,e⟩ := ForestLateList.mem (small a0 g1 g2 u0 o) (small a0 g2 g1 v0 o.symm) u0 v0
  let B := den (horizon n)
  let W := pad n+8*M n
  have b1 : 0<β := by unfold β A;positivity
  have b2 : 0<B := by unfold B den A;positivity
  have i : c*z≤B*v+B*W := by
    apply Nat.le_of_mul_le_mul_left _ b1
    unfold B W
    linarith only [Nat.mul_le_mul_left (den (horizon n)) j,congrArg (fun w => w*z) e]
  have i' : B*v≤c*z+B*W := by
    apply Nat.le_of_mul_le_mul_left _ b1
    unfold B W
    linarith only [Nat.mul_le_mul_left (den (horizon n)) k,congrArg (fun w => w*z) e]
  have h1 : c*z/B≤v+W := Nat.div_le_of_le_mul (by linarith only [i])
  have h2 : v≤c*z/B+W := by
    have u := (Nat.div_lt_iff_lt_mul b2).mp (Nat.lt_succ_self (c*z/B))
    apply Nat.le_of_lt_succ
    apply Nat.lt_of_mul_lt_mul_left (a:=B)
    linarith only [u,i']
  obtain ⟨p0,q0⟩ := mem_Ioc.mp V
  have small0 : W<tol n := (slack a0).2
  refine ⟨c,f0,mem_Ioc.mpr ?_,?_⟩
  · unfold normal;constructor <;>omega
  unfold B at h1 h2
  unfold Around normal;omega

theorem lift (a0 : 2^128≤n) {U : Finset ℕ} (t0 : z∈U) (Z : z∈shell n) (V : v∈shell n)
    (g : ∀ y∈extra n U,y∈shell n → Apart n y v) : Shield n z v := by
  refine ⟨StripPoolAfter.lift (by have := (StripPoolRates.room a0).1;omega) U t0 Z V g,?_⟩
  intro x t y u L R b c p P q Q l m h
  obtain ⟨d,e,s,f⟩ := cover a0 Z V L R b c P Q h
  exact g _ (mem_union_right _ (mem_biUnion.mpr ⟨z,t0,mem_image_of_mem _ e⟩)) s f
#print axioms cover
#print axioms lift
end
end StripPoolShield
