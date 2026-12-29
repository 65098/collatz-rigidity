import DensityRange
import PortResidualDrop

namespace DensityDescent
open Classical CrossScale Clock24 Finset FloorVisits PortResidualMask PortResidualDrop
open IslandPortRatioRelayFiber
noncomputable section
variable {n y b t z : ℕ}

theorem regular (a : y ≤ 2^n) (e : y ∉ blocked n) (h : b ≤ n)
    (l : Landing (2^b) y z t) (v : 2^(b-1) ≤ z) (w : t ≤ 5*n) :
    clean n b z := by
  by_contra p
  apply e
  have u : y < 2^(n+1) := a.trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
  have r := Competition.oddsBound y t
  exact mem_inter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _,a⟩,mem_biUnion.mpr
    ⟨b,mem_range.mpr (Nat.lt_succ_of_le h),mem_biUnion.mpr
      ⟨(z,t,odds y t),mem_product.mpr ⟨test (mem_Icc.mpr ⟨v,l.2.1⟩) p,
        mem_product.mpr ⟨mem_range.mpr (by simp only [steps];omega),mem_range.mpr
          (by simp only [steps];omega)⟩⟩,mem_filter.mpr ⟨mem_range.mpr u,u.le,l,rfl⟩⟩⟩⟩

/-- A single exceptional set pays for every first crossing, with the same time budget. -/
theorem descend (a : y ≤ 2^n) (e : y ∉ blocked n) :
    ∃ j ≤ 5*n, run y j ≤ 2^(stop n) := by
  suffices go : ∀ b ≤ n, (∃ j, j+5*b ≤ 5*n ∧ run y j ≤ 2^b) →
      ∃ j ≤ 5*n, run y j ≤ 2^(stop n) from go n le_rfl ⟨0,by omega,a⟩
  intro b
  induction b using Nat.strong_induction_on with
  | h b ih =>
    rintro h ⟨j,w,r⟩
    by_cases p : b ≤ stop n
    · exact ⟨j,by omega,r.trans (Nat.pow_le_pow_right (by decide) p)⟩
    obtain ⟨t,u,f⟩ := FloorUnion.least (P:=fun i => run y i ≤ 2^b) ⟨j,r⟩
    have d := f j r
    have l : Landing (2^b) y (run y t) t :=
      ⟨rfl,u,fun i g => Nat.lt_of_not_ge (fun x => (f i x).not_gt g)⟩
    by_cases v : run y t ≤ 2^(b-1)
    · exact ih (b-1) (by omega) (by omega) ⟨t,by omega,v⟩
    have g := regular a e h l (by omega) (by omega)
    refine ih (4*b/5) (by omega) (by omega) ⟨t+b,by omega,?_⟩
    rw [shifted]
    exact PortResidualDrop.drop g (by omega) u

def bits (s : ℕ) := (3^(s+1)).log2 + 1

theorem width (s : ℕ) : 3^(s+1) < 2^(bits s) ∧ 2^(bits s) ≤ 6*3^s ∧ s ≤ bits s := by
  have p : (3:ℕ)^(s+1) < 2^(bits s) := Nat.lt_log2_self
  refine ⟨p,?_,?_⟩
  · unfold bits
    rw [pow_succ]
    have g := Nat.log2_self_le (by positivity : (3:ℕ)^(s+1) ≠ 0)
    have e := pow_succ (3:ℕ) s
    omega
  · by_contra! h
    have g := Nat.pow_le_pow_right (by decide : 0 < 2) (show bits s ≤ s+1 by omega)
    exact p.not_ge (g.trans (Nat.pow_le_pow_left (by decide) _))

open PortResidualBand
def slow (s y : ℕ) : Prop := ∀ i ≤ 5*bits s, 2^(stop (bits s)) < run y i
open Classical in
def exceptional (d H s : ℕ) := (layer d H s).filter (slow s)

theorem small (d H s : ℕ) :
    (exceptional d H s).card * (s+1)^4 ≤ 6*3^s := by
  obtain ⟨p,q,r⟩ := width s
  have sub : exceptional d H s ⊆ blocked (bits s) := by
    intro x X
    obtain ⟨a,b⟩ := mem_filter.mp X
    by_contra e
    obtain ⟨j,w,v⟩ := descend (((limits a).2.1.2.trans p).le) e
    exact (b j w).not_ge v
  exact (Nat.mul_le_mul (card_le_card sub) (Nat.pow_le_pow_left (Nat.succ_le_succ r) 4)).trans
    ((PortResidualMask.cost _).trans q)
#print axioms descend
#print axioms small
end
end DensityDescent
