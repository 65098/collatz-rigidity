import RimValue
namespace RimRoots
open Finset Classical CrossScale NetBad NetSum RimAnchor RimClass RimAP Filter Topology
noncomputable section
variable {x a H : ℕ}

def first (x : ℕ) := Nat.find (show ∃ y, basin x y from ⟨x,self x⟩)
def heads (H : ℕ) := (Finset.range H).filter fun a => E a ∧ first a = a
def rest (H x : ℕ) := E x ∧ H ≤ first x
def mass (H : ℕ) := ∑ a ∈ heads H, weight a

theorem inside (x : ℕ) : basin x (first x) := Nat.find_spec _
theorem least (h : basin x a) : first x ≤ a := Nat.find_min' _ h

theorem common (h : basin x a) : first x = first a := by
  have e := same h
  exact le_antisymm (least (e.symm ▸ inside a)) (least (e ▸ inside x))

theorem fixed (p : E x) (h : first x < H) : first x ∈ heads H :=
  mem_filter.mpr ⟨mem_range.mpr h,contained p (inside x),(common (inside x)).symm⟩

theorem stable (H x : ℕ) : rest H (T x) ↔ rest H x := by
  rw [rest,rest,NetBad.stable,←common (show basin x (T x) from ⟨0,1,rfl⟩)]

theorem partition (H x : ℕ) :
    part E x = part (rest H) x + ∑ a ∈ heads H, part (basin a) x := by
  have test (a) (h : a ∈ heads H) (u : basin a x) : E x ∧ first x = a ∧ a<H := by
    obtain ⟨v,w,g⟩ := mem_filter.mp h
    exact ⟨contained w u,(common u).symm.trans g,mem_range.mp v⟩
  by_cases h : E x ∧ first x < H
  · have u : basin (first x) x := by rw [←same (inside x)];exact self x
    rw [sum_eq_single_of_mem (first x) (fixed h.1 h.2)]
    · simp [part,rest,h.1,h.2.not_ge,u]
    intro a b g
    exact if_neg fun v => g (test a b v).2.1.symm
  rw [sum_eq_zero (fun a v => show part (basin a) x = 0 from if_neg fun u =>
    h ⟨(test a v u).1,(test a v u).2.1.symm ▸ (test a v u).2.2⟩),add_zero]
  have e : rest H x ↔ E x := ⟨And.left,fun b => ⟨b,le_of_not_gt fun c => h ⟨b,c⟩⟩⟩
  simp only [part,e]

theorem account (H : ℕ) : ScaleBad.density = RimAP.dens (rest H) + mass H := by
  have u : F = net (rest H) + ∑ a ∈ heads H, net (basin a) := by
    unfold F net
    have f := fun a (_ : a ∈ heads H) => paid (basin a)
    rw [←Summable.tsum_finsetSum (f:=fun a => part (basin a)) f,
      ←(paid (rest H)).tsum_add (summable_sum f)]
    exact tsum_congr (partition H)
  unfold ScaleBad.density mass weight RimAP.dens
  rw [u,mul_add,add_div,mul_sum,sum_div]
#print axioms account
end
end RimRoots
