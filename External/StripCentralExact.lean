-- Lean 4.30.0-rc2. Independent module.
import StripCentralJoin
namespace StripCentralExact
open Erdos1135 Erdos1135.ND.PositiveDensity
open NDGeom2ShiftedWideSymmetricRootSideUniformFloorState
open StripPoolExtend Clock24 FloorVisits CrossScale Finset GateTest
noncomputable section
local notation "State" => NDGeom2ShiftedWideSymmetricRootSideUniformFloorState
variable {b n r y z k q e t A : ℕ}

open StripCentralBlock StripCentralSeed StripCentralJoin
variable {P J m : ℕ}
def bill (b n q P J m : ℕ) :=
  2*base b (n+1)*(thin P+2) + m*cost b q P J

theorem reach (p : 0<z) (u : z%3≠0) (h : 1≤P) (b0 : 2^80≤b)
    (D : Dense b q y n) (C : ℕ) (mix : Tao.syracFineScaleMixingAt 6 (C:ℝ))
    (s : explicitLogarithmicSeedGeneration b C≤n)
    (a : 0<A) (w : A<base b J) (f : 14^m*A<15^m) :
    ∃ x t,Rise P z x A t ∧ 2*A≤t+bill b n q P J m ∧ t≤2*A+bill b n q P J m := by
  induction m generalizing A z with
  | zero => simp at f;omega
  | succ m ih =>
    by_cases v : 2*base b (n+1)≤A
    · obtain ⟨j,l,r,a0,w0⟩ := StripCentralJoin.choose w v
      obtain ⟨x,d,t,R,k,g,c,e⟩ := block p u h b0 D C mix s l.le (by omega : 0<j)
      have i := width_guard b0 j
      have b1 : b≤base b j := by
        have := base_mono b (by omega : 1≤j)
        simpa [base,explicitSeedFloor] using this
      have g0 : d<A := by omega
      have f0 : 14^m*(A-d)<15^m := by
        have a1 := Nat.mul_le_mul_left (14^m) (show 15*(A-d)≤14*A by omega)
        rw [pow_succ,pow_succ] at f
        apply Nat.lt_of_mul_lt_mul_left (a:=15)
        linarith only [a1,f]
      have h0 : 0<t := by by_contra! h0; have q0 := R.2.2.2.1;rw [show t=0 by omega,odds] at q0;omega
      have zx : 2*z≤x := by simpa [run] using R.2.2.2.2.1 0 h0
      obtain ⟨x',t',u',l',r'⟩ := ih (z:=x) (A:=A-d) (by omega) R.1 (by omega) (by omega) f0
      have e0 := compose R u' (by omega)
      rw [Nat.sub_add_cancel g0.le] at e0
      have b2 := cost_mono b q P r.le
      refine ⟨x',t'+t,e0,?_⟩
      unfold bill at *
      simp only [Nat.succ_mul m]
      omega
    obtain ⟨x,t,U,H⟩ := short p u h a
    have e := Nat.mul_le_mul_right (thin P+2) (le_of_not_ge v)
    rw [mul_add A] at e
    refine ⟨x,t,U,?_⟩
    unfold bill;omega

def Available (b n q : ℕ) :=
  ∀ (P A J m z : ℕ), 1≤P → 0<A → A<base b J → 14^m*A<15^m → 0<z → z%3≠0 →
    ∃ x t,Rise P z x A t ∧ 2*A≤t+bill b n q P J m ∧ t≤2*A+bill b n q P J m

theorem uniform (b0 : 2^80≤b) : ∃ n q,Available b n q := by
  let C := explicitSyracuseMixingCoefficient
  let n := explicitLogarithmicSeedGeneration b C
  obtain ⟨q,y,d⟩ := seed b0 n
  have D : Dense b q y n := fun r o l _ => d r o l
  refine ⟨n,q,fun P A J m z h a w f p u => ?_⟩
  exact reach p u h b0 D C explicitSyracuseMixing_six (le_refl n) a w f

#print axioms uniform
#print axioms reach
end
end StripCentralExact
