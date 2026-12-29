-- Lean 4.30.0-rc2. One side of every clock box has a common flat interval.
import GuardLinkJumpMove
namespace GuardLinkJumpBox
open GuardLinkJump GuardLinkJumpSafe GuardLinkJumpMove GuardLinkPoolPhase GuardLinkWordTight
open ForestPoolPairs IslandPortRatioPoolWord IslandPortRatioPoolMatch IslandPortRatioPalette
open IslandPortRatioRelay GuardDualTable
noncomputable section
variable {n w O T : ℕ} {P : Pair n}
abbrev Arm (n : ℕ) := Col n × Bool
def oddN (P : Pair n) (i : Arm n) := if i.2 then p (row P) i.1 else o (row P) i.1
def timeN (P : Pair n) (i : Arm n) := if i.2 then (row P).t i.1 else (row P).m i.1
def Box (P : Pair n) (O T w : ℕ) (i : Arm n) :=
  O≤oddN P i ∧ oddN P i≤O+w ∧ T≤timeN P i ∧ timeN P i≤T+w
def weight (P : Pair n) (O T w : ℕ) (i : Arm n) :=
  (3:ℤ)^(oddN P i-O)*2^(T+w-timeN P i)
theorem factor {i : Arm n} (h : Box P O T w i) (x y : ℕ) :
    let s := slot P x y i.1 i.2
    let u := weight P O T w i
    0<u ∧ u≤2^(3*w) ∧ u*3^O*s.M=s.A*2^(T+w) := by
  have A : a P i.1 i.2=3^oddN P i := by unfold a mult oddN;split <;> rfl
  have M : m P i.1 i.2=2^timeN P i := by unfold m den timeN;split <;> rfl
  unfold Box at h
  dsimp only [slot,weight]
  rw [A,M]
  push_cast
  refine ⟨by positivity,?_,?_⟩
  · calc
      _ ≤ ((2:ℤ)^2)^w*2^w := mul_le_mul
        ((pow_le_pow_left₀ (by decide : (0:ℤ)≤3) (by decide : (3:ℤ)≤2^2) _).trans
          (pow_le_pow_right₀ (by decide) (by omega)))
        (pow_le_pow_right₀ (by decide) (by omega)) (by positivity) (by positivity)
      _ = _ := by rw [←pow_mul,←pow_add,show 2*w+w=3*w by omega]
  calc
    _ = (3:ℤ)^(oddN P i-O+O)*2^(T+w-timeN P i+timeN P i) := by rw [pow_add,pow_add];ring
    _ = _ := by rw [Nat.sub_add_cancel h.1,Nat.sub_add_cancel h.2.2.2]
theorem same {i j : Arm n} (h : Box P O T w i) (g : Box P O T w j) (x y : ℕ) :
    ratio (slot P x y i.1 i.2) (slot P x y j.1 j.2) (weight P O T w j) (weight P O T w i) := by
  apply show ∀ {a b : ℤ}, a*2^(T+w)=b*2^(T+w) → a=b from
    fun e => mul_right_cancel₀ (by positivity) e
  have l := (factor h x y).2.2
  have r := (factor g x y).2.2
  linear_combination
    (weight P O T w j)*(slot P x y j.1 j.2).M*l -
    (weight P O T w i)*(slot P x y i.1 i.2).M*r
theorem flat (h : 2^128≤n) (p : real P) (x y : ℕ) (z : ℤ) {L : ℕ}
    (l : 3*w+1+L<cut n) (O T : ℕ) :
    let f := fun i : Arm n => project (slot P x y i.1 i.2)
    (∀ i,Box P O T w i → f i (z+2^L)=f i z) ∨
    (∀ i,Box P O T w i → f i (z-2^L)=f i z) := by
  let F := fun i : {i // Box P O T w i} => slot P x y i.val.1 i.val.2
  have m0 := move F z (D:=2^(3*w)) (L:=2^L) (by positivity) (by positivity)
  have r : ∀ i, (2:ℤ)^(3*w)*((F i).A*(2*2^L)) < (F i).M := by
    intro i
    rw [mul_left_comm,←pow_succ',←pow_add]
    exact (mul_lt_mul_of_pos_left (pow_lt_pow_right₀ (by decide) (by omega : 3*w+(L+1)<cut n))
      (F i).ha).trans_le (slope h p _ _)
  have q := m0 r (fun i j => ⟨_,_,(factor j.property x y).1,(factor i.property x y).1,
    same i.property j.property x y,(min_le_left _ _).trans (factor j.property x y).2.1⟩)
  exact q.imp (fun a i b => a ⟨i,b⟩) (fun a i b => a ⟨i,b⟩)
#print axioms flat
end
end GuardLinkJumpBox
