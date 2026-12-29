-- Lean 4.30.0-rc2. Joint compression at one clock for adjacent genuine inputs.
import GuardLinkBothGood
namespace GuardLinkBothWindow
open Clock24 CrossScale Finset OddCharge GuardLinkBothGood
variable {B x y : ℕ}
def width (B : ℕ) := 904*B/1000
def pad (B : ℕ) := B/1000+2
theorem rate (a : 1000000≤B) (h : Good B x) : 3^odds x B≤2^width B := by
  have := h.2.1
  apply (Nat.pow_le_pow_right (by decide : 0<3)
    (by omega : odds x B≤41*(odds x B/41+1))).trans
  rw [pow_mul]
  apply (Nat.pow_le_pow_left (by decide : 3^41≤2^65) _).trans
  rw [←pow_mul];exact Nat.pow_le_pow_right (by decide) (by unfold width;omega)

theorem near (a : 1000000≤B) (h : Good B x) (e : odds x B=odds y B)
    (w : x≤y+2^(B-width B)) : run x B<run y B+2^pad B := by
  have t := h.2.2
  have u := ordered y B
  unfold loss top base at *
  rw [←e] at u
  have g : 3^odds x B*2^(B-width B)≤2^B :=
    (Nat.mul_le_mul_right _ (rate a h)).trans_eq (by rw [←pow_add,Nat.add_sub_of_le (by unfold width;omega : width B≤B)])
  have v : 2^B*run x B≤3^odds x B*x+2^B*2^(B/1000) := by omega
  have f : 2^B≤2^B*2^(B/1000) := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  apply Nat.lt_of_mul_lt_mul_left (a:=2^B)
  rw [pad,pow_add,show (2:ℕ)^2=4 by decide]
  linarith only [u,v,g,f,Nat.mul_le_mul_left (3^odds x B) w,Nat.two_pow_pos B]

theorem eqMod {x y m : ℕ} (g : x%m=y%m) (l : x<y+m) (r : y<x+m) : x=y := by
  have a := Nat.mod_add_div x m
  have b := Nat.mod_add_div y m
  rcases lt_trichotomy (x/m) (y/m) with e|e|e
  · have i := Nat.mul_le_mul_left m (Nat.succ_le_iff.mpr e)
    rw [Nat.mul_succ] at i;omega
  · rw [e,g] at a;omega
  have i := Nat.mul_le_mul_left m (Nat.succ_le_iff.mpr e)
  rw [Nat.mul_succ] at i;omega

abbrev Tag (B : ℕ) := Fin (B+1) × Fin (2^pad B)
def tag (B x : ℕ) : Tag B := (⟨_,Nat.lt_succ_of_le (ForestGateFiber.oddCount x B)⟩,
  ⟨_,Nat.mod_lt (run x B) (Nat.two_pow_pos _)⟩)
theorem lock (a : 1000000≤B) (h : Good B x) (g : Good B y)
    (e : tag B x=tag B y) (w : x≤y+2^(B-width B)) (v : y≤x+2^(B-width B)) :
    run (x+2^B) B=run (y+2^B) B ∧ odds (x+2^B) B=odds (y+2^B) B := by
  have f : odds x B=odds y B := congrArg (fun u : Tag B => u.1.val) e
  have r : run x B%(2^pad B)=run y B%(2^pad B) := congrArg (fun u : Tag B => u.2.val) e
  have u := eqMod r (near a h f w) (near a g f.symm v)
  have l := DeepFork.shadow x 1 B
  have m := DeepFork.shadow y 1 B
  simp only [mul_one] at l m
  rw [l.1,m.1,l.2,m.2,u,f];exact ⟨rfl,rfl⟩
#print axioms lock
end GuardLinkBothWindow
