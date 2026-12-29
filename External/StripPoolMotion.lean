-- Lean 4.30.0-rc2. Compare actual affinely rescaled states through a future clock.
import StripPoolUnion
namespace StripPoolMotion
open GuardDualFuture ForestGateFamily GuardDualTable StripPoolAfter StripPoolClock
open StripNearTest StripPreSpan StripPoolCharge FloorVisits CrossScale Clock24 Finset
noncomputable section
variable {n K x y z v t u r s p q : ℕ}
theorem one (k : 0<K) (a : High (4*K) x t)
    (h : 4*K*(A (odds x t) u*x) ≤ (4*K+1)*(A (odds y u) t*y)) :
    K*run x t≤(K+1)*run y u := by
  have l := loss (by omega : 1≤4*K) a
  have e := OddCharge.ordered y u
  unfold OddCharge.base OddCharge.top at e
  unfold A at h
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<16*K*2^t*2^u)
  linarith only [Nat.mul_le_mul_left (4*K*2^u) l,
    Nat.mul_le_mul_left (4*K+1) h,Nat.mul_le_mul_left ((4*K+1)^2*2^t) e,
    Nat.mul_le_mul_right (2^t*2^u*run y u) (by omega : 1≤8*K)]

theorem move (k : 0<K) (a : High (4*K) x t) (b : High (4*K) y u)
    (h : Close (4*K) (A (odds x t) u*x) (A (odds y u) t*y)) :
    Close K (run x t) (run y u) :=
  ⟨one k a h.1,one k b h.2⟩

theorem spare (a : 2^128≤n) : 2^early n*(4*floorAt n) ≤ 2^(height n-1) := by
  have := (StripPoolRates.room a).1
  unfold StripPoolClock.early floorAt prec horizon g speed
  rw [show (4:ℕ)=2^2 from rfl,←pow_add,←pow_add,←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem above (a : 2^128≤n) (h : z∈shell n) (l : p≤early n) :
    4*floorAt n ≤ run z p := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos p)
  apply (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<2) l)).trans
  exact (spare a).trans ((mem_Ioc.mp h).1.le.trans ((Nat.le_mul_of_pos_left z
    (by positivity : 0<3^odds z p)).trans (OddCharge.ordered z p)))

theorem whole (a : 2^128≤n) (h : z∈shell n) (g : Landing (2^height n) x z t)
    (m : t≤M n) (l : p≤early n) :
    High (4*prec n) x (t+p) := by
  obtain ⟨A,B,_⟩ := limits a
  have c : 4*floorAt n≤2^height n :=
    (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos (early n))).trans
      ((spare a).trans (Nat.pow_le_pow_right (by decide) (Nat.sub_le ..)))
  intro i b
  apply (Nat.mul_le_mul_left _ (show t+p≤horizon n by omega)).trans
  rw [mul_assoc]
  change 4*floorAt n≤_
  rcases lt_or_ge i t with f|f
  · exact c.trans (g.2.2 _ f).le
  rw [show i=t+(i-t) by omega,shifted,g.1]
  exact above a h (by omega)

theorem exclude (a : 2^128≤n) (S : Strong n z v) (Z : z∈shell n) (V : v∈shell n)
    (l : Landing (2^height n) x z t) (m : Landing (2^height n) y v u)
    (t0 : t≤M n) (u0 : u≤M n) (b : p≤early n) (c : q≤early n) :
    ¬Close (4*prec n) (A (odds x t+odds z p) (u+q)*x)
      (A (odds y u+odds v q) (t+p)*y) := by
  intro h
  have d := free (t:=0) a Z (i:=p) (by omega)
  have e := free (t:=0) a V (i:=q) (by omega)
  simp only [Within,Nat.sub_zero] at d e
  apply S.2
  refine ⟨p,by have := d.1;omega,q,by have := e.1;omega,pay d,pay e,?_⟩
  have g := move (show 0<prec n from Nat.two_pow_pos _) (whole a Z l t0 b)
    (whole a V m u0 c)
  rw [ChargeLanding.splitOdds,ChargeLanding.splitOdds y,shifted,shifted y,l.1,m.1] at g
  exact g h
#print axioms move
#print axioms whole
#print axioms exclude
end
end StripPoolMotion
