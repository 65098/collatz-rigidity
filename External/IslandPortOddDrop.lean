-- Lean 4.30.0-rc2. Imports the workspace StripPostClock and IslandPortRealMenu.
-- A genuinely small odd state before a meeting, without an additive height error.
import StripPostClock
import IslandPortRealMenu
namespace IslandPortOddDrop
open StripPostClock IslandPortMenuPool IslandPortMenuFee IslandPortMultiAnchor
open OddCharge StripAnchor CrossScale Clock24 GuardSourceTower Classical
noncomputable section

def tiny (_j _W _d _c : ℕ) : Table := fun _ W _ => Finset.range (radius W)
def remove (j : ℕ) := bad j ∪ IslandPortMenuPool.loss C tiny j
theorem fitsTiny : FitsBook C tiny := by
  refine fun j w d => ⟨(Finset.card_range _).le,fun _ _ B W r => ?_⟩
  unfold tiny radius unit
  rw [Finset.card_range]
  exact Nat.pow_le_pow_right (by decide) (by omega)
theorem paid : Summable (mass remove) :=
  ForestWindowGrid.unionPaid StripPostClock.paid (IslandPortMenuPool.paid C tiny fitsTiny)

theorem big {j W y u : ℕ} (f : y<2^(j+1)) (v : y∉remove j)
    (w : 96≤W) (b : j≤W^8) (s : W≤u) (a : u≤j) :
    radius W ≤ run (y%2^(u+1)) (u+1+W) := by
  let V : Finset ℕ := {u+1}
  have p : ∀ i∈V, W ≤ i ∧ i≤j+1 := by
    intro i h; have r : i=u+1 := Finset.mem_singleton.mp h;omega
  have q : sep W V := by
    intro i h r o
    have : i=u+1 := Finset.mem_singleton.mp h
    have : r=u+1 := Finset.mem_singleton.mp o
    omega
  have h : 0∈C j W V.card := Finset.mem_range.mpr (Nat.two_pow_pos _)
  have e : y∉IslandPortMenuPool.loss C tiny j := fun g => v (Finset.mem_union_right _ g)
  obtain ⟨i,r,no⟩ := fails f e w b (Finset.singleton_nonempty _) p q h
  have g : i=u+1 := Finset.mem_singleton.mp r
  subst i
  exact le_of_not_gt fun l => no (Finset.mem_range.mpr l)

def scale (W : ℕ) := 2^(4*unit W-1)
theorem drop {W x d : ℕ} (w : 384≤W) (a : radius W≤x) (l : d<limit W)
    (p : radius W≤correction x d) :
    ∃ i<d, run x i%2=1 ∧ scale W*(3*run x i+1)<x := by
  have c : 2*(d*scale W)<radius W := by
    have e : 2*(limit W*scale W)=radius W := by
      unfold limit scale radius
      rw [← pow_add,← pow_succ',show unit W+(4*unit W-1)+1=5*unit W by unfold unit;omega]
    rw [← e]
    exact Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right l (Nat.two_pow_pos _)) (by decide)
  by_contra! h
  have z := (IslandPortRealMenu.near (L:=scale W) (x:=x) (n:=d) h).resolve_left
    (by omega)
  rw [mul_add] at z
  have u : OddCharge.loss x d ≤ 3^odds x d*(2*(d*scale W)) := by
    unfold OddCharge.loss base;omega
  have t := Nat.div_le_div_right (c:=3^odds x d) u
  rw [Nat.mul_div_cancel_left _ (by positivity)] at t
  exact c.not_ge (p.trans t)

theorem necessary {j W y k u d t : ℕ} (f : y<2^(j+1)) (v : y∉remove j)
    (w : 384≤W) (b : j≤W^8) (s : k+W≤u) (a : u≤j) (z : k+1<2^(bits W))
    (p : d<limit W) (q : t<limit W)
    (m : run (y%2^(u+1)) (u+1+W+d)=run (y%2^(k+1)) t) :
    let x := run (y%2^(u+1)) (u+1+W)
    ∃ i<d, run x i%2=1 ∧ scale W*(3*run x i+1)<x := by
  have r := StripPostClock.necessary f (fun e => v (Finset.mem_union_left _ e))
    (by omega) b s a z p q m
  exact drop w (big f v (by omega) b (by omega) a) p r.1
#print axioms necessary
#print axioms paid
end
end IslandPortOddDrop
