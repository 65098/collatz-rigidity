-- Lean 4.30.0-rc2. A small ternary residue separates pivot words and collapses the repeated row.
import GuardLinkFourPaths
namespace GuardLinkLoss
open GuardDualTable GuardLinkFan GuardLinkSuffix GuardLinkRestart GuardLinkTwinKeys
open GuardLinkCollapse GuardLinkApart GuardLinkCohort GuardLinkLocalBins
open ForestGateFamily ForestGateUniversal IslandRestart CrossScale Clock24 OddCharge Finset Classical
noncomputable section
variable {n : ℕ} {F : Data n} {j r k : Fin (n+1)} {L R : Finset ℕ} {z : ℕ}
def budget (n m k : ℕ) := cap n+2*2^(m-k)
theorem bound {m k : ℕ} (a : 5000≤n) (p : InBlock k n) (l : k<m) :
    span n m k≤4*budget n m k*2^depth n k := by
  have u := p.1
  have e : 16*2^(m-height n)=4*(2*2^(m-k))*2^depth n k := by
    unfold depth
    rw [pow_succ,show 4*(2*2^(m-k))*(2^(k-height n)*2)=16*(2^(m-k)*2^(k-height n)) by ring,
      ←pow_add,show m-k+(k-height n)=m-height n by unfold height;omega]
  unfold span budget
  rw [e,mul_add,add_mul]
  exact Nat.add_le_add_right (scale a p) _
theorem residue {x t q : ℕ} (h : q≤odds x t) :
    loss x t ≡ 2^t*run x t [MOD 3^q] := by
  have e : top x t=loss x t+OddCharge.base x t := (Nat.sub_add_cancel (ordered x t)).symm
  change loss x t ≡ top x t [MOD 3^q]
  rw [e]
  exact (show loss x t ≡ loss x t [MOD 3^q] from rfl).add (show 0 ≡ OddCharge.base x t [MOD 3^q] from
    (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (Nat.pow_dvd_pow 3 h) _)).symm)
theorem separate {x y t d q U : ℕ} (p : First d x t) (s : First d y t)
    (h : t≤U) (b : 5*U<3^q) (o : q≤odds x t) (r : y≤x+4*U*2^d)
    (g : run x t<run y t) : loss x t%3^q≠loss y t%3^q := by
  intro e
  have f : loss x t ≡ loss y t [MOD 3^q] := e
  have c : Nat.Coprime (3^q) (2^t) := ((by decide : Nat.Coprime 3 2).pow_left _).pow_right _
  have m := Nat.ModEq.cancel_left_of_coprime c ((residue o).symm.trans
    (f.trans (residue (show q≤odds y t by rw [←same p s];exact o))))
  have a := Nat.le_of_dvd (Nat.sub_pos_of_lt g) ((Nat.modEq_iff_dvd' g.le).mp m)
  have w := narrow s p h r
  omega
theorem deep {h k x t : ℕ} (a : 5000≤n) (m : InBlock h n) (p : InBlock k n)
    (g : ¬IslandLadderMass.exceptional h x) (u : First (depth n k) x t) : GuardPackShape.base n≤odds x t := by
  have l := Nat.pow_le_pow_left (show 1000*(n+2)≤1001*(n+1) by omega) 6
  rw [mul_pow,mul_pow] at l
  obtain ⟨m1,m2⟩ := m
  have b := p.1
  have t1 : IslandPortRatioFour.cut n<t := by
    by_contra! w
    unfold IslandLadderMass.exceptional at g
    obtain ⟨v,z,_,r⟩ := IslandLadder.ladder g 1800 (by omega)
    have G := (IslandPortRatioFour.scales a (h:=h) ⟨m1,m2⟩ p).2.2.1
    apply z.2 t (by omega)
    unfold Hit
    apply le_trans _ u.1
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
      (by unfold depth height;omega))
  have f := firstRatio u
  have E : 2^t<2^(1+2*odds x t+depth n k) := by
    apply f.trans_le
    rw [pow_add,pow_add,pow_one,mul_assoc,pow_mul]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _))
  have ti : t<1+2*odds x t+depth n k := lt_of_not_ge (fun e => E.not_ge (Nat.pow_le_pow_right (by decide) e))
  have := p.2
  unfold IslandPortRatioFour.cut GuardPackShape.base depth height at *
  omega
theorem bothDeep {h k x t c : ℕ} (a : 5000≤n) (m : InBlock h n) (p : InBlock k n)
    (g : x∈StripGateDual.both h) (b : c≤1)
    (u : First (depth n k) (x+c) t) : GuardPackShape.base n≤odds (x+c) t := by
  apply deep a m p _ u
  interval_cases c
  · exact (mem_filter.mp (mem_filter.mp g).1).2
  exact (mem_filter.mp g).2
#print axioms separate
#print axioms deep
end
end GuardLinkLoss
