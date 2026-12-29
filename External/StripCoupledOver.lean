-- Lean 4.30.0-rc2. Independent finite control on original adjacent sources.
import StripCoupledSpaced
namespace StripCoupledOver
open Clock24 CrossScale GateTest FloorVisits Finset Classical StripPrice GuardClockTail
noncomputable section
variable {j x y u v a b t m n i : ℕ}

open StripCoupledWide IslandRestart OddCharge
def Band (j x : ℕ) := 2^(40000*j)≤x ∧ x≤2^(40000*j)+2^(40000*j) ∧
  ∀ m≤40001*j,8*odds x m≤4*m+20*j ∧ 4*m≤8*odds x m+21*j

theorem band (p : 2^48≤j) (s : t∈pool j) (c : a≤1) : Band j (X j t+a) :=
  by
    have r := StripCoupledGuard.band p s c
    refine ⟨r.1,r.2.1,?_⟩
    intro m h
    by_cases k : m≤40000*j
    · have := r.2.2 m k
      omega
    have f := r.2.2 (40000*j) le_rfl
    have e := ChargeLanding.splitOdds (X j t+a) (40000*j) (m-40000*j)
    have := ForestGateFiber.oddCount (run (X j t+a) (40000*j)) (m-40000*j)
    rw [Nat.add_sub_of_le (by omega : 40000*j≤m)] at e
    omega

theorem early (_p : 2^48≤j) (a : Band j x) (l : i<40001*j) : ¬IslandRestart.Hit (11000*j) x i := by
  intro r
  unfold IslandRestart.Hit at r
  have u := Nat.pow_le_pow_left r 2
  rw [mul_pow,←pow_mul,←pow_mul,←pow_mul,mul_comm (odds _ _),pow_mul 3] at u
  have e := (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
    (by decide : 2^3≤3^2) (odds x i))).trans u
  rw [←pow_mul,←pow_add] at e
  have := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp e
  have := a.2.2 i l.le
  omega

theorem diff (p : 2^48≤j) (c : Band j x) (d : Band j y) (l : m≤n) (w : n≤40001*j)
    (e : run x m=run y n) : n≤m+100*j := by
  let k := n-m
  have r := IslandRestart.box (t:=n) (fun i h => early p d (h.trans_le w))
  have z : y+n*2^(11000*j)≤4*x := by
    have g : n*2^(11000*j)≤2^(40000*j) := by
      apply (Nat.mul_le_mul_right _ (w.trans (show 40001*j≤2^(j+1) by rw [pow_succ]; have := room p;omega))).trans
      rw [←pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have := c.1;have := d.2.1;omega
  have t : top y n=2^k*top x m := by
    unfold top;rw [e,←mul_assoc,←pow_add,Nat.sub_add_cancel l]
  have a := ((Nat.mul_le_mul_left (2^k) (ordered x m)).trans_eq t.symm).trans
    (r.trans (Nat.mul_le_mul_left _ z))
  unfold base at a
  rw [←mul_assoc,←mul_assoc] at a
  have b := Nat.le_of_mul_le_mul_right a ((Nat.two_pow_pos _).trans_le c.1)
  have v := Nat.mul_le_mul_right 4 (Nat.pow_le_pow_right (by decide : 0<3)
    (show odds y n≤odds x m+(odds y n-odds x m) by omega))
  rw [pow_add, mul_right_comm] at v
  have f := b.trans v
  rw [mul_assoc, mul_comm 4,mul_comm (3^odds x m)] at f
  have g := Nat.le_of_mul_le_mul_right f (Nat.pow_pos (by decide : 0<3))
  have h := Nat.pow_le_pow_left g 5
  rw [mul_pow,←pow_mul,←pow_mul,mul_comm (odds _ _-_),pow_mul 3] at h
  have u := h.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 3^5≤2^8) _))
  rw [show (4:ℕ)^5=2^10 by decide,←pow_mul,←pow_add] at u
  have := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp u
  have := c.2.2 m (l.trans w)
  have := d.2.2 n w
  unfold k at *;omega

theorem clock (p : 2^48≤j) (c : Band j x) (d : Band j y) (l : m≤n) (w : n≤40001*j)
    (h : y≤x+2^(10000*j)) (g : x≤y+2^(10000*j))
    (e : run x m=run y n) : m=n ∧ odds x m=odds y n := by
  have k := diff p c d l w e
  have b : (40001*j+100*j)*2^(11000*j+100*j+1)≤2^(13000*j) := by
    have u : 40001*j+100*j≤2^(j+1) := by rw [pow_succ];have := room p;omega
    apply (Nat.mul_le_mul_right _ u).trans
    rw [←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have r : 2^(10000*j)+2^(13000*j)≤2^(14000*j) := by
    have := Nat.pow_le_pow_right (by decide : 0<2) (show 10000*j≤13000*j by omega)
    have v := Nat.pow_le_pow_right (by decide : 0<2) (show 13000*j+1≤14000*j by omega)
    rw [pow_succ] at v;omega
  have a : 2^(100*j)*2^(14000*j)<2^(40000*j) := by
    rw [←pow_add];exact Nat.pow_lt_pow_right (by decide) (by omega)
  have z := StripCross.collision (by omega : 0<40001*j) (fun _ => early p c) (fun _ => early p d)
    l (by omega : n≤40001*j+100*j) k b (by omega : y+2^(13000*j)≤x+2^(14000*j))
    (by omega) (a.trans_le c.1) (a.trans_le d.1) e
  exact ⟨z.1,z.2.1⟩
#print axioms clock
end
end StripCoupledOver

