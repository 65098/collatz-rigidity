import SignedMass
namespace LowTransfer
open SignedMass LandingSpread OddCharge ChargeLanding ChargeSeparation CrossScale Clock24

structure Arm where
  x : Nat
  i : Nat
  j : Nat

def F (a : Arm) := top a.x (a.i+a.j)
def G (a : Arm) := base a.x (a.i+a.j)
def U (a : Arm) := top (run a.x a.i) a.j
def V (a : Arm) := base (run a.x a.i) a.j
def Good (R : Nat) (a : Arm) :=
  0 < a.x ∧ (4*R+1)*loss a.x a.i ≤ top a.x a.i

theorem compare (a : Arm) (R : Nat) (p : Good R a) :
    U a*G a ≤ F a*V a ∧ 4*R*(F a*V a) ≤ (4*R+1)*(U a*G a) := by
  obtain ⟨x,i,j⟩ := a
  change 0<x ∧ (4*R+1)*loss x i ≤ top x i at p
  have m := ordered x i
  have h := p.2
  unfold loss at h
  rw [Nat.mul_sub,Nat.succ_mul] at h
  have n : 4*R*top x i ≤ (4*R+1)*base x i := by omega
  have eq : (U ⟨x,i,j⟩ * G ⟨x,i,j⟩) * top x i =
      (F ⟨x,i,j⟩ * V ⟨x,i,j⟩) * base x i := by
    simp only [U,G,F,V,top,base,shifted,splitOdds,Nat.pow_add];ac_rfl
  have px := pos x i p.1
  constructor
  · apply Nat.le_of_mul_le_mul_right _ px
    rw [eq]
    exact Nat.mul_le_mul_left _ m
  · apply Nat.le_of_mul_le_mul_right _ px
    rw [Nat.mul_assoc,Nat.mul_assoc (4*R+1),eq,Nat.mul_left_comm (4*R),
        Nat.mul_left_comm (4*R+1)]
    exact Nat.mul_le_mul_left _ n

theorem one (a b c d : Arm) (R : Nat) (r : 4 ≤ R)
    (pa : Good R a) (pb : Good R b) (pc : Good R c) (pd : Good R d)
    (near : 4*R*((U a*V b)*(V c*U d)) ≤ (4*R+1)*((V a*U b)*(U c*V d))) :
    R*((F a*G b)*(G c*F d)) ≤ (R+1)*((G a*F b)*(F c*G d)) := by
  have h := Nat.mul_le_mul (Nat.mul_le_mul (compare a R pa).2 (compare d R pd).2)
    (Nat.mul_le_mul (Nat.mul_le_mul (compare b R pb).1 (compare c R pc).1) near)
  let T := V a*V b*V c*V d*(U a*U b*U c*U d)
  have p (e : Arm) (he : Good R e) : 0 < V e ∧ 0 < U e := by
    have g : 0 < run e.x e.i := by
      have g := pos e.x e.i he.1
      unfold top at g
      exact (Nat.pos_of_mul_pos_left g)
    exact ⟨Nat.mul_pos (Nat.pow_pos (by decide)) g,pos _ _ g⟩
  obtain ⟨va,ua⟩ := p a pa
  obtain ⟨vb,ub⟩ := p b pb
  obtain ⟨vc,uc⟩ := p c pc
  obtain ⟨vd,ud⟩ := p d pd
  have pt : 0 < T := by unfold T; repeat' first | assumption | apply Nat.mul_pos
  have g : (4*R)^3*((F a*G b)*(G c*F d)) ≤ (4*R+1)^3*((G a*F b)*(F c*G d)) := by
    apply Nat.le_of_mul_le_mul_right _ pt
    unfold T
    simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul]
    exact Nat.le_trans (Nat.le_of_eq (by ac_rfl : _ = _)) (Nat.le_trans h (Nat.le_of_eq (by ac_rfl)))
  have m : R*(4*R+1)^3 ≤ (R+1)*(4*R)^3 := by
    have k := Nat.mul_le_mul_left R (show 1≤R by omega)
    have l := Nat.mul_le_mul_left R k
    simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul,Nat.mul_add,Nat.add_mul,Nat.mul_one,
      Nat.mul_assoc,Nat.mul_left_comm R 4] at *
    omega
  apply Nat.le_of_mul_le_mul_left _ (show 0 < (4*R)^3 from Nat.pow_pos (by omega))
  rw [Nat.mul_left_comm _ R,Nat.mul_left_comm ((4*R)^3) (R+1)]
  apply Nat.le_trans (Nat.mul_le_mul_left _ g)
  rw [← Nat.mul_assoc,← Nat.mul_assoc (R+1)]
  exact Nat.mul_le_mul_right _ m

theorem low (a b c d : Arm) (R : Nat) (r : 4 ≤ R)
    (pa : Good R a) (pb : Good R b) (pc : Good R c) (pd : Good R d)
    (near : Near (4*R) (U a*V b) (V a*U b) (U c*V d) (V c*U d)) :
    Near R (F a*G b) (G a*F b) (F c*G d) (G c*F d) := by
  constructor
  · exact one a b c d R r pa pb pc pd near.1
  · have h := near.2
    rw [Nat.mul_comm (V a*U b),Nat.mul_comm (U a*V b)] at h
    rw [Nat.mul_comm (G a*F b),Nat.mul_comm (F a*G b)]
    exact one c d a b R r pc pd pa pb h

theorem budget (a : Arm) (R M L : Nat) (hx : 0<a.x)
    (p : Prefix a.x a.i M L) (cap : (4*R+1)*L ≤ 3*M+4) : Good R a :=
  ⟨hx,small _ _ _ _ _ p cap⟩
#print axioms low
#print axioms budget
end LowTransfer

namespace LowTransfer
open SignedMass LandingSpread OddCharge ChargeLanding ChargeSeparation CrossScale Clock24 RatioMass

def left (x i k : Nat → Nat) (a : Nat) : Arm := ⟨x a,i a,k a⟩
def right (x j l : Nat → Nat) (h a : Nat) : Arm := ⟨x a+h,j a,l a⟩

theorem lowMass (A N c D L H M R : Nat) (f : Nat → Bool)
    (x i j k l : Nat → Nat)
    (pa : 0 < A) (pn : 2 ≤ N) (pc : c < 2*A) (pd : D ≤ N)
    (pr : 4 ≤ R) (cap : (4*R+1)*H ≤ 3*M+4)
    (form : ∀ a, x a = A*(N+a)+c)
    (prefixes : ∀ a < N, f a = true →
      Prefix (x a) (i a) M H ∧ Prefix (x a+A*D) (j a) M H)
    (good : ∀ a < N, f a = true →
      run (x a) (i a+k a) = run (x a+A*D) (j a+l a) ∧
      odds (x a) (i a+k a) ≤ odds (x a+A*D) (j a+l a)+L ∧
      odds (x a+A*D) (j a+l a) ≤ odds (x a) (i a+k a)+L)
    (same : ∀ a b, a ≤ b → b < N → f a = true → f b = true →
      Near (4*R)
        (U (left x i k a)*V (right x j l (A*D) a))
        (V (left x i k a)*U (right x j l (A*D) a))
        (U (left x i k b)*V (right x j l (A*D) b))
        (V (left x i k b)*U (right x j l (A*D) b))) :
    R*D*hits f N ≤ (2*L+1)*(R*D+16*(N*N)) := by
  apply SignedMass.mass A N c D L R f (fun a => i a+k a) (fun a => j a+l a)
    pa pn pc pd pr x form good
  intro a b ab hb fa fb
  have g (t : Nat) (ht : t<N) (ft : f t = true) :
      Good R (left x i k t) ∧ Good R (right x j l (A*D) t) := by
    have hx : 0 < x t := by
      rw [form]
      have := Nat.mul_pos pa (show 0<N+t by omega)
      omega
    exact ⟨budget _ R M H hx (prefixes t ht ft).1 cap,
      budget _ R M H (show 0<x t+A*D by omega) (prefixes t ht ft).2 cap⟩
  obtain ⟨u,v⟩ := g a (by omega) fa
  obtain ⟨w,z⟩ := g b hb fb
  exact low _ _ _ _ R pr u v w z (same a b ab hb fa fb)
#print axioms lowMass
end LowTransfer
