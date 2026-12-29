-- Lean 4.30.0-rc2. Any inverse suffix, including ones never listed by the selection procedure.
import StripPoolMotion
namespace StripPoolInverse
open GuardDualFuture ForestGateFamily GuardDualTable StripPoolAfter StripPoolClock
open StripNearTest StripPreSpan StripPoolCharge FloorVisits CrossScale Clock24 Finset
noncomputable section
variable {n K x y z v t u r s p q : ℕ}
open StripPoolMotion

def admits (n t p : ℕ) := p≤early n ∧ 2^p*(4*prec n*(t+p))≤2^(height n-1)
theorem admitted (a : 2^128≤n) (m : t≤M n) (l : p≤early n) : admits n t p := by
  obtain ⟨e,f,_⟩ := limits a
  refine ⟨l,?_⟩
  apply le_trans _ (spare a)
  apply Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) l)
  rw [mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega : t+p≤horizon n))

theorem depth (a : 2^128≤n) (l : p≤early n) (b : t+p≤2^(g n-13-p)) : admits n t p := by
  have := (StripPoolRates.room a).1
  refine ⟨l,?_⟩
  apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ b)).trans
  unfold prec g
  unfold StripPoolClock.early at l
  rw [show (4:ℕ)=2^2 from rfl,←pow_add,←pow_add,←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem highAt (h : z∈shell n) (g : Landing (2^height n) x z t)
    (m : admits n t p) : High (4*prec n) x (t+p) := by
  intro i b
  rcases lt_or_ge i t with f|f
  · exact (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos p)).trans
      (m.2.trans ((Nat.pow_le_pow_right (by decide : 0<2) (Nat.sub_le ..)).trans
        (g.2.2 _ f).le))
  rw [show i=t+(i-t) by omega,shifted,g.1]
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos (i-t))
  exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<2)
    (by omega : i-t≤p))).trans (m.2.trans ((mem_Ioc.mp h).1.le.trans
      ((Nat.le_mul_of_pos_left z (by positivity : 0<3^odds z (i-t))).trans
        (OddCharge.ordered z (i-t)))))

theorem extended (a : 2^128≤n) (S : Strong n z v) (Z : z∈shell n) (V : v∈shell n)
    (l : Landing (2^height n) x z t) (m : Landing (2^height n) y v u)
    (t0 : admits n t p) (u0 : admits n u q) :
    ¬Close (4*prec n) (A (odds x t+odds z p) (u+q)*x)
      (A (odds y u+odds v q) (t+p)*y) := by
  intro h
  have b := t0.1
  have c := u0.1
  have d := free (t:=0) a Z (i:=p) (by omega)
  have e := free (t:=0) a V (i:=q) (by omega)
  simp only [Within,Nat.sub_zero] at d e
  apply S.2
  refine ⟨p,by have := d.1;omega,q,by have := e.1;omega,pay d,pay e,?_⟩
  have g := move (show 0<prec n from Nat.two_pow_pos _) (highAt Z l t0)
    (highAt V m u0)
  rw [ChargeLanding.splitOdds,ChargeLanding.splitOdds y,shifted,shifted y,l.1,m.1] at g
  exact g h

theorem mismatch (a : 2^128≤n) (S : Strong n z v) (Z : z∈shell n) (V : v∈shell n)
    (l : Landing (2^height n) x z t) (m : Landing (2^height n) y v u)
    (t0 : admits n t p) (u0 : admits n u q) (same : t+p=u+q)
    (close : Close (4*prec n) x y) :
    odds x t+odds z p ≠ odds y u+odds v q := by
  intro e
  apply extended a S Z V l m t0 u0
  rw [same,e]
  exact ⟨by rw [mul_left_comm, mul_left_comm (4*prec n+1)];exact Nat.mul_le_mul_left _ close.1,
    by rw [mul_left_comm, mul_left_comm (4*prec n+1)];exact Nat.mul_le_mul_left _ close.2⟩
#print axioms depth
#print axioms extended
#print axioms mismatch
end
end StripPoolInverse
