import PhaseFork
namespace PhaseFork
open OddCharge ChargeSeparation ChargeLanding Clock24 CrossScale LandingSpread

def Band (r u v P Q : Nat) : Prop :=
  ∃ n m : Nat, 100*(2^n*P^r*v) ≤ 101*(2^m*Q^r*u) ∧
    100*(2^m*Q^r*u) ≤ 101*(2^n*P^r*v)

theorem convert (a b c d P Q s t r u v : Nat) (pp : 0<P)
    (e : a*d*P*2^t = c*b*Q*2^s)
    (h : Band r u v P Q) :
    ∃ k l : Nat, 100*(2^k*a^r*(d^r*u)) ≤ 101*(2^l*b^r*(c^r*v)) ∧
      100*(2^l*b^r*(c^r*v)) ≤ 101*(2^k*a^r*(d^r*u)) := by
  obtain ⟨n,m,f,g⟩ := h
  have z := congrArg (fun x : Nat => x^r) e
  simp only [Nat.mul_pow,← Nat.pow_mul] at z
  let T := 2^(s*r)*c^r*b^r
  have x : (2^(m+t*r)*a^r*(d^r*u))*P^r = (2^m*Q^r*u)*T := by
    rw [Nat.pow_add]
    calc
      _ = 2^m*u*(a^r*d^r*P^r*2^(t*r)) := by ac_rfl
      _ = _ := by rw [z];unfold T;ac_rfl
  have y : (2^(n+s*r)*b^r*(c^r*v))*P^r = (2^n*P^r*v)*T := by
    rw [Nat.pow_add];unfold T;ac_rfl
  refine ⟨m+t*r,n+s*r,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_right _ (show 0<P^r from Nat.pow_pos pp)
    rw [Nat.mul_assoc 100,Nat.mul_assoc 101,x,y,← Nat.mul_assoc 100,← Nat.mul_assoc 101]
    exact Nat.mul_le_mul_right _ g
  · apply Nat.le_of_mul_le_mul_right _ (show 0<P^r from Nat.pow_pos pp)
    rw [Nat.mul_assoc 100,Nat.mul_assoc 101,x,y,← Nat.mul_assoc 100,← Nat.mul_assoc 101]
    exact Nat.mul_le_mul_right _ f

def Edge (x i k z j l r u v : Nat) :=
  run x (i+k)=run z (j+l) ∧
  Band r u v (jointNum x i k * jointDen z j l) (jointNum z j l * jointDen x i k)

theorem induce (x i k z j l r u v : Nat) (px : 0<x) (pz : 0<z)
    (g : Edge x i k z j l r u v) :
    Window r (top z j^r*v) (den z j^r*u) x i := by
  have h (q n : Nat) (p : 0<q) : 0 < run q n := by
    have f := pos q n p
    unfold top at f
    exact Nat.pos_of_mul_pos_left f
  have a : 0 < jointNum x i k := Nat.mul_pos (Nat.pow_pos (by decide)) (pos _ _ (h _ _ px))
  have b : 0 < jointDen z j l := Nat.mul_pos (Nat.pow_pos (by decide)) (h _ _ pz)
  exact convert _ _ _ _ _ _ (i+k) (j+l) _ _ _ (Nat.mul_pos a b)
    (meet _ _ _ _ _ _ g.1) g.2

theorem jointFork (x y z i j b k l m n r u v M H : Nat)
    (px : 0<x) (pz : 0<z) (pu : 0<u) (pv : 0<v) (p : 0<r) (le : x≤y)
    (lo : x ≤ 16*r*(y-x)) (hi : 4*r*(y-x) ≤ x)
    (cx : Prefix x i M H) (cy : Prefix y j M H) (cap : (128*r+1)*H ≤ 3*M+4)
    (ex : Edge x i k z b m r u v) (ey : Edge y j l z b n r u v) : False :=
  fork x y i j r _ _ M H px (Nat.mul_pos (Nat.pow_pos (pos _ _ pz)) pv)
    (Nat.mul_pos (Nat.pow_pos (Nat.pow_pos (by decide))) pu) p le lo hi cx cy cap
    (induce _ _ _ _ _ _ _ _ _ px pz ex) (induce _ _ _ _ _ _ _ _ _ (by omega) pz ey)
#print axioms jointFork
end PhaseFork
