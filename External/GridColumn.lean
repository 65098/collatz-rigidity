import GridRate
namespace GridColumn
open Finset Classical CrossScale Clock24 GateTest FuseCount FuseWarm GridRate
noncomputable section
variable {T r H h c N v : ℕ} {X : ℕ → ℕ}

def size (H : ℕ) := 2^(51*(H*H))
def dev (r v : ℕ) := CentralSupport.delta (r*r) (odds v (r*r))
def proxy (r y : ℕ) := 3^(r*r/2)*y
def entry (r y v : ℕ) := v+2^(r*r)*y

theorem small (p : 0 < r) (f : v < 2^(r*r)) :
    run v (r*r) ≤ 2^((2*r)*(2*r)) := by
  let a := r*r
  have e := IslandPortRatioFutureDrop.affine v a
  have b : 3^odds v a ≤ (2:ℕ)^(2*a) := by
    rw [pow_mul]
    exact (Nat.pow_le_pow_right (by decide : 0<3) (Competition.oddsBound v a)).trans
      (Nat.pow_le_pow_left (by decide) _)
  have q : 0<a := Nat.mul_pos p p
  have g : v+2^a ≤ 2^a*2 := by change v < 2^a at f;omega
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos a)
  apply (Nat.le_add_right _ _).trans (e.trans ((Nat.mul_le_mul b g).trans _))
  rw [show 2^(2*a)*(2^a*2) = 2^a*(2^(2*a)*2) by ring,←pow_succ]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by unfold a at *;nlinarith))

theorem pay (l : line X) (u : FuseTime.Ready T) (p : 0 < r) (k : K T+51 ≤ r)
    (z : 2*r ≤ H) (a : size H ≤ N) {D : ℕ}
    (i : h ≤ D) (b : c ≤ 2^((2*r)*(2*r))) :
    H*(∑ j ∈ range N, diff (X j) (3^h*X j+c)) ≤ 2*N*(513*r+256*D) := by
  by_cases g : D ≤ H
  · let R := max (2*r) D
    have w : R ≤ H := max_le z g
    have v : 2^(clock H R) ≤ N := by
      apply le_trans _ a
      apply Nat.pow_le_pow_right (by decide : 0<2)
      unfold clock
      have := Nat.mul_self_le_mul_self w
      omega
    have f : c ≤ 2^(R*R) := b.trans (Nat.pow_le_pow_right (by decide)
      (Nat.mul_self_le_mul_self (le_max_left ..)))
    have t : price T R ≤ 513*(r:ℝ)+256*D := by
      have e : (R:ℝ) ≤ 2*r+D := by exact_mod_cast (show R ≤ 2*r+D by unfold R;omega)
      unfold price
      linarith
    have j := GridRate.uniform l u (by omega : 0<H) (i.trans (le_max_right ..)) f v
    have y := j.trans (mul_le_mul_of_nonneg_left t (by positivity))
    exact_mod_cast y
  · have m : (∑ j ∈ range N, diff (X j) (3^h*X j+c)) ≤ ∑ _ ∈ range N, (1:ℕ) := by
      apply sum_le_sum
      intro j _
      unfold diff;split <;> omega
    simp only [sum_const,card_range,smul_eq_mul,mul_one] at m
    exact (Nat.mul_le_mul (by omega : H ≤ D) m).trans (by nlinarith)

theorem scaled (l : line X) (s : ℕ) : line (fun i => 3^s*X i) := by
  obtain ⟨x,d,u,e⟩ := l
  refine ⟨3^s*x,3^s*d,?_,fun i => ?_⟩
  · rw [Nat.mul_mod,Nat.pow_mod,u];simp
  · dsimp only;rw [e];ring

theorem column (l : line X) (u : FuseTime.Ready T) (p : 0 < r) (k : K T+51 ≤ r)
    (z : 2*r ≤ H) (a : size H ≤ N) (f : v < 2^(r*r)) :
    H*(∑ i ∈ range N, diff (entry r (X i) v) (proxy r (X i))) ≤
      4*N*(513*r+256*dev r v) := by
  let s := odds v (r*r)
  let t := r*r/2
  let m := min s t
  let Y := fun i => 3^m*X i
  have g : line Y := scaled l m
  have e : s-m ≤ dev r v ∧ t-m ≤ dev r v := by
    unfold dev CentralSupport.delta m s t;omega
  let A := fun i => 3^(s-m)*Y i+run v (r*r)
  let C := fun i => 3^(t-m)*Y i+0
  have point (i : ℕ) : diff (entry r (X i) v) (proxy r (X i)) ≤
      diff (Y i) (A i)+diff (Y i) (C i) := by
    have E : Converges (entry r (X i) v) ↔ Converges (A i) := by
      change (∃ j, run (v+2^(r*r)*X i) j=1) ↔ ∃ j, run (A i) j=1
      rw [WordCover.reach _ (r*r),(DeepFork.shadow ..).2]
      unfold A Y
      rw [←mul_assoc,←pow_add,Nat.sub_add_cancel (min_le_left ..),add_comm]
    have F : proxy r (X i) = C i := by
      unfold C Y
      rw [←mul_assoc,←pow_add,Nat.sub_add_cancel (min_le_right ..),add_zero]
      rfl
    rw [F]
    unfold diff
    rw [E]
    split_ifs <;> first | omega | tauto
  apply (Nat.mul_le_mul_left H (sum_le_sum fun i _ => point i)).trans
  rw [sum_add_distrib,mul_add]
  have A0 := pay g u p k z a e.1 (small p f)
  have C0 := pay g u p k z a e.2 (Nat.zero_le _)
  exact (Nat.add_le_add A0 C0).trans (by apply le_of_eq;ring)
#print axioms column
end
end GridColumn
