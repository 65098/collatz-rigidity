import RimDilate
namespace RimSlope
open Finset Classical CrossScale Clock24 RimStay RimAP Filter Topology
noncomputable section
variable {t z N i j : ℕ}

def period (t : ℕ) := 6*2^t
def slope (t z i : ℕ) := 3^(odds z i)*(6*2^(t-i))
def cap (t z : ℕ) := (range (t+1)).sup (slope t z)
def base (t z : ℕ) := (range (t+1)).sup (run z)
def width (t z N : ℕ) := (range N).sup fun j => if safe N t (z+period t*j) then j+1 else 0

theorem pos (t : ℕ) : 0 < period t := by unfold period;positivity

theorem affine (h : i≤t) (z j : ℕ) :
    run (z+period t*j) i = run z i + slope t z i*j := by
  have g := (DeepFork.shadow z (6*2^(t-i)*j) i).2
  rw [←mul_assoc (2^i),←mul_assoc (2^i),mul_comm (2^i) 6,
    mul_assoc 6 (2^i),←pow_add,Nat.add_sub_of_le h] at g
  exact g.trans (by unfold slope;ring)

theorem positive (t z : ℕ) : 0 < cap t z :=
  lt_of_lt_of_le (by unfold slope;positivity : 0 < slope t z 0)
    (le_sup (f:=slope t z) (mem_range.mpr (Nat.succ_pos _)))

theorem small (v : safe N t (z+period t*j)) : cap t z*j<N := by
  obtain ⟨i,h,e⟩ := exists_mem_eq_sup (range (t+1)) (nonempty_range_iff.mpr (by omega)) (slope t z)
  have a : i≤t := Nat.le_of_lt_succ (mem_range.mp h)
  have l := v i a
  rw [affine a] at l
  rw [cap,e];omega

theorem test (t z N j : ℕ) : j < width t z N ↔ safe N t (z+period t*j) := by
  constructor
  · intro h
    obtain ⟨k,_,p⟩ := Finset.lt_sup_iff.mp h
    by_cases v : safe N t (z+period t*k)
    · rw [if_pos v] at p
      intro i w
      rw [affine w]
      have a := v i w
      rw [affine w] at a
      exact lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left _
        (Nat.le_of_lt_succ p)) _) a
    rw [if_neg v] at p;omega
  intro v
  have l := small v
  have u : j<N := (Nat.le_mul_of_pos_left _ (positive t z)).trans_lt l
  apply Finset.lt_sup_iff.mpr
  exact ⟨j,mem_range.mpr u,by rw [if_pos v];omega⟩

theorem lower (t z N : ℕ) : N ≤ cap t z*(width t z N+(base t z+1)) := by
  by_contra! u
  have e : safe N t (z+period t*width t z N) := by
    intro i h
    have a := mem_range.mpr (Nat.lt_succ_of_le h)
    have d : run z i ≤ base t z := le_sup (f:=run z) a
    have b : slope t z i ≤ cap t z := le_sup (f:=slope t z) a
    rw [affine h]
    rw [mul_add] at u
    have := Nat.le_mul_of_pos_left (base t z+1) (positive t z)
    have := Nat.mul_le_mul_right (width t z N) b
    omega
  exact (lt_irrefl _) ((test ..).mpr e)

theorem upper (t z N : ℕ) : cap t z * width t z N ≤ N + cap t z*(base t z+1) := by
  cases h : width t z N with
  | zero => simp
  | succ j =>
    have l := small ((test t z N j).mp (by omega))
    rw [Nat.mul_succ,Nat.mul_succ (cap t z) (base t z)]
    omega
#print axioms test
end
end RimSlope
