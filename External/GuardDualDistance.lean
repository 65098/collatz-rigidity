-- Lean 4.30.0-rc2. Includes the first crossing step of the lower threshold.
import GuardDualLate
namespace GuardDualDistance
open GuardDualTable GuardDualSync GuardDualStrip GuardDualHalf GuardDualShift GuardDualFuture
open GuardDualLate ForestGateFamily ForestDualGate GateTest Classical Finset Filter
open CrossScale hiding T
open FloorVisits IslandPortGateDest
noncomputable section
variable {n : ℕ}
def above (n x t : ℕ) := ∀ i<t, 2*(K n*T n)≤run x i
theorem last {x t : ℕ} (u : K n*T n≤x) (v : above n x t) : K n*T n≤run x t := by
  cases t with
  | zero => exact u
  | succ t =>
    have h := v t (Nat.lt_succ_self _)
    rw [run,CrossScale.T];split <;> omega
theorem wide {x y K T : ℕ} (u : K*T≤x) (v : K*T≤y) (e : ¬Close K x y) :
    x+T<y ∨ y+T<x := by
  by_contra! a
  apply e
  constructor <;> linarith only [u,v,Nat.mul_le_mul_left K a.1,Nat.mul_le_mul_left K a.2]
theorem start {F : Data n} (a : 2^128≤n) (d : Ok F) (j : Fin (n+1)) :
    K n*T n≤F.z j ∧ K n*T n≤F.v j := by
  obtain ⟨h,b,m,t,_⟩ := d.2 j
  have l := (mem_filter.mp (StripGateDual.edgeOf (mem_filter.mp b).1)).2.1
  have g : 2^height n<X F j := (Nat.pow_lt_pow_right (by decide : 1<2)
    (show height n<F.h j by have := h.1;unfold height;omega)).trans_le l
  have c : 2*(K n*T n)≤2^height n := by
    rw [K,T,← pow_add,← pow_succ']
    have := Nat.le_self_pow (by decide : 6≠0) (n+1)
    exact Nat.pow_le_pow_right (by decide) (by unfold extra height;omega)
  have z {x y i} (p : Landing (2^height n) x y i) (r : 2^height n < x) : K n*T n≤y := by
    have w : 0 < i := by
      cases i with
      | zero => have e : x=y := p.1;have := p.2.1;omega
      | succ i => omega
    have := highSide p w
    omega
  exact ⟨z m g,z t (by omega)⟩
def Separated (F : Data n) := ∀ j l,F.h l+9≤F.h j →
    ∀ t≤T n,∀ u≤T n, above n (F.z j) t → above n (F.v l) u →
      run (F.z j) t+T n<run (F.v l) u ∨ run (F.v l) u+T n<run (F.z j) t
theorem distance {F : Data n} (a : 2^128≤n) (d : Ok F) (f : Far (K n) (T n) F) :
    Separated F := by
  intro j l h t e u g v w
  apply wide (last (start a d j).1 v) (last (start a d l).2 w)
  intro q
  apply f j l h
  exact ⟨t,e,u,g,fun i b => (Nat.mul_le_mul_left _ e).trans (by have := v i b;omega),
    fun i b => (Nat.mul_le_mul_left _ g).trans (by have := w i b;omega),q⟩
theorem forced (bad : ∃ x,0<x ∧ ¬Converges x) :
    ∃ᶠ n in atTop, ∃ (S : Finset ℕ) (D : ℕ → Data n), Ordered S D ∧
      (∀ i∈S, Far (K n) (T n) (D i) ∧ Separated (D i)) ∧
      2^bits n < (S.card+1)*2^(charge n+1) := by
  apply ((GuardDualLate.forced bad).and_eventually (eventually_ge_atTop (2^128))).mono
  rintro n ⟨⟨S,D,g,d,q⟩,a⟩
  exact ⟨S,D,g,fun i v => ⟨d i v,distance a (g.1.1.1 i v) (d i v)⟩,q⟩
#print axioms forced
end
end GuardDualDistance
