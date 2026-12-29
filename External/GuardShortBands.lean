-- Lean 4.30.0-rc2. Either arbitrarily short rich forests or bounded dyadic totals.
import GuardShortGrid
namespace GuardShortBands
open GuardShortForest GuardShortGrid GuardSourceTower GuardBloomWindow GuardBloomCost Filter
noncomputable section

def Big := ∀ C : ℝ, ∃ᶠ n in atTop, M n+C<M (2*n)
def Tight (E : ℕ → Finset ℕ) (w Q d R h : ℕ) :=
  ∃ H, h<H ∧ R*(H-h)≤h ∧ Packed E w Q d H h

theorem slice {f : ℕ → ℝ} {B : ℝ} {n m k : ℕ} (v : f n+k*B<f (n+k*m)) :
    ∃ i<k, f (n+i*m)+B<f (n+(i+1)*m) := by
  by_contra! u
  have p (j : ℕ) (a : j≤k) : f (n+j*m)≤f n+j*B := by
    induction j with
    | zero => simp
    | succ j ih =>
      have r := u j a
      rw [Nat.cast_succ]
      linarith [ih (by omega)]
  exact v.not_ge (p k le_rfl)

set_option exponentiation.threshold 6400 in
theorem localize {E : ℕ → Finset ℕ} (s : Summable (mass E)) {n R w Q d : ℕ}
    (p : 0<R) (a : 2*R≤n) (b : 2^6144≤n)
    (v : M n + ((2*R:ℕ):ℝ)*budget w Q d + (∑' i, mass E i)<M (2*n)) :
    ∃ h, n≤h ∧ h<3*n ∧ Tight E w Q d R h := by
  let m := n/(2*R)+1
  have low : n<2*R*m := by
    unfold m
    rw [Nat.mul_succ]
    have := Nat.mod_lt n (show 0<2*R by omega)
    have := Nat.mod_add_div n (2*R)
    omega
  have high : R*m≤n := by
    unfold m
    have t := Nat.mul_div_le n (2*R)
    rw [mul_assoc] at t
    rw [Nat.mul_succ];omega
  have z : balance E n+((2*R:ℕ):ℝ)*budget w Q d < balance E (n+2*R*m) := by
    have y : total E (n+2*R*m) ≤ ∑' i, mass E i :=
      s.sum_le_tsum _ (fun _ _ => by unfold mass;positivity)
    have x : 0≤total E n := by unfold total;exact Finset.sum_nonneg (fun _ _ => by unfold mass;positivity)
    unfold balance
    linarith only [x,y,v,GuardBloomWindow.mono (show 2*n≤n+2*R*m by omega)]
  obtain ⟨i,t,u⟩ := slice z
  obtain ⟨h,l,r,q⟩ := collect (b.trans (Nat.le_add_right _ _))
    (Nat.add_le_add_left (Nat.mul_le_mul_right m (Nat.le_succ i)) _) u
  have j := Nat.mul_le_mul_right m (show i+1≤2*R from t)
  rw [mul_assoc 2 R m] at j
  rw [Nat.succ_mul] at r j q
  refine ⟨h,by omega,by omega,_,r,?_,q⟩
  exact (Nat.mul_le_mul_left R (show n+(i*m+m)-h≤m by omega)).trans (high.trans (by omega))

set_option exponentiation.threshold 6400 in
theorem often (g : Big) {E : ℕ → Finset ℕ} (s : Summable (mass E)) (w Q d R : ℕ) (p : 0<R) :
    ∃ᶠ h in atTop, Tight E w Q d R h := by
  apply frequently_atTop.2
  intro N
  obtain ⟨n,v,b⟩ := ((g (((2*R:ℕ):ℝ)*budget w Q d + ∑' i, mass E i)).and_eventually
    (eventually_ge_atTop (max (max N (2*R)) (2^6144)))).exists
  obtain ⟨h,a,_,u⟩ := localize s p (by omega : 2*R≤n) (by omega) (w:=w) (Q:=Q) (d:=d)
    (by rwa [add_assoc])
  exact ⟨h,by omega,u⟩

theorem obstruction {E : ℕ → Finset ℕ} (s : Summable (mass E)) {w Q d R : ℕ} (p : 0<R)
    (v : ∀ᶠ h in atTop, ¬Tight E w Q d R h) :
    ∃ C : ℝ, ∀ᶠ n in atTop, M (2*n)≤M n+C := by
  have b : ¬Big := fun g => (often g s w Q d R p) v
  simpa only [Big,not_forall,not_frequently,not_lt] using b
#print axioms localize
#print axioms often
#print axioms obstruction
end
end GuardShortBands
