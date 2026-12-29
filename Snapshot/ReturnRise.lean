-- Lean 4.19 / 4.30-rc2. GuardPair, RiseClock, ReverseSieve.
import GuardPair
import RiseClock
import Proofs.ReverseSieve
namespace ReturnRise
open CrossScale Clock24 GateTest FloorRoot StableEntry GuardPair

-- At ANY site of the orbit, two or more rises followed by two halvings.
theorem toll {a b k q : Nat} (g : Guard a a) (site : Hits b a)
    (e : b+1=2^(k+2)*q) (drop : run b (k+2)%4=0) :
    4*(a+1)≤3*(b+1) := by
  have h := RiseClock.climb e
  rw [show (3:Nat)^(k+2)=3*3^(k+1) by rw [Nat.pow_succ'],Nat.mul_assoc] at h
  obtain ⟨y,u,_,v,w⟩ := RiseClock.witness (h:=k) (by decide : 0<1) e
    RiseClock.short (by rw [show (2:Nat)^2=4 by decide];omega)
  obtain ⟨i,t⟩ := site
  have l := g (i+(k+(1+1)+2)) y (k+2) v (by rw [shifted a i,t];exact w)
  rw [Nat.pow_add,show (2:Nat)^2=4 by decide,Nat.mul_comm _ 4,Nat.mul_assoc] at e
  omega

-- A terminal block starts on the orbit, climbs k+2 times and halves h+2
-- times to a. No bound on the length of the rest of the cycle.
theorem terminal {a b k h q : Nat} (g : Guard a a) (site : Hits b a)
    (e : b+1=2^(k+2)*q) (d : run b (k+2)=2^(h+2)*a) :
    4*3^(k+2)<3*2^(k+2+(h+2)) := by
  have p := RiseClock.climb e
  rw [d] at p
  have v : run b (k+2)%4=0 := by
    rw [d,Nat.pow_add,show (2:Nat)^2=4 by decide,Nat.mul_comm _ 4,Nat.mul_assoc];omega
  have l := toll g site e v
  have s := Nat.mul_le_mul_left (3^(k+2)) l
  rw [e,Nat.mul_left_comm (3^(k+2)) 3,Nat.mul_left_comm (3^(k+2)) (2^(k+2)),← p,
    Nat.mul_left_comm (3^(k+2)) 4,← Nat.mul_assoc] at s
  have w : 2^(h+2)*a+1 < 2^(h+2)*(a+1) := by
    have := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 2≤h+2)
    rw [Nat.mul_add,Nat.mul_one];omega
  have z := Nat.lt_of_le_of_lt s (Nat.mul_lt_mul_of_pos_left
    (Nat.mul_lt_mul_of_pos_left w (Nat.pow_pos (by decide : 0<2))) (by decide : 0<3))
  rw [← Nat.mul_assoc (2^(k+2)),← Nat.pow_add,← Nat.mul_assoc 3] at z
  exact Nat.lt_of_mul_lt_mul_right z

theorem initial {a k q : Nat} (g : Guard a a) (e : a+1=2^(k+2)*q) :
    run a (k+2)%4≠0 := fun d => by
  have := toll g (show Hits a a from ⟨0,rfl⟩) e d
  omega
#print axioms terminal
end ReturnRise

namespace ReturnRise
open CrossScale Clock24 GateTest FloorRoot StableEntry GuardPair ReverseSieve

theorem forbid {a : Nat} (g : Guard a a) (r : Row) (v : Valid r) :
    a%modulus r ≠ r.residue := by
  intro h
  obtain ⟨u,t⟩ := lift r v (a/modulus r)
  rw [← h,Nat.mod_add_div] at u
  have m := g 0 _ _ t u
  have := Nat.mul_le_mul_right (a/modulus r) (Nat.le_of_lt v.2.2.2.1)
  have := v.2.1
  have := Nat.mod_add_div a (modulus r)
  omega

theorem residue {a b k h q : Nat} (g : Guard a a)
    (e : b+1=2^(k+2)*q) (d : run b (k+2)=2^h*a) :
    h%2=1 ∨ h%6=4 := by
  have p := RiseClock.climb e
  rw [d,Nat.pow_add,show (3:Nat)^2=9 by decide,Nat.mul_comm _ 9,Nat.mul_assoc] at p
  have b1 : a%9≠2 := forbid g ⟨1,1,2,1⟩ (by decide)
  have b2 : a%9≠8 := forbid g ⟨5,1,8,1⟩ (by decide)
  have y : (2^h*a)%9=8 := by omega
  rw [Nat.mul_mod,PortTable.residues] at y
  have l : h%2=1 ∨ h%6=0 ∨ h%6=2 ∨ h%6=4 := by omega
  rcases l with z|z|z|z
  · exact .inl z
  · rw [z] at y;omega
  · rw [z] at y;omega
  · exact .inr z

theorem mod27 (h : Nat) : 2^h%27=2^(h%18)%27 := by
  have w (k : Nat) : 2^(18*k)%27=1 := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Nat.mul_succ,Nat.pow_add,Nat.mul_mod,ih]
  conv => lhs; rw [← Nat.mod_add_div h 18,Nat.pow_add,Nat.mul_mod,w]
  simp

theorem residue3 {a b k h q : Nat} (g : Guard a a)
    (e : b+1=2^(k+3)*q) (d : run b (k+3)=2^h*a) :
    (h%2=1 ∨ h%6=4) ∧ h%18≠1 ∧ h%18≠13 := by
  have s := residue (k:=k+1) g e d
  have p := RiseClock.climb e
  rw [d,Nat.pow_add,show (3:Nat)^3=27 by decide,Nat.mul_comm _ 27,Nat.mul_assoc] at p
  have b1 : a%27≠13 := forbid g ⟨11,3,13,2⟩ (by decide)
  have b2 : a%27≠22 := forbid g ⟨19,3,22,2⟩ (by decide)
  have y : (2^h*a)%27=26 := by omega
  rw [Nat.mul_mod,mod27] at y
  refine ⟨s,?_,?_⟩
  · intro z;rw [z] at y;omega
  · intro z;rw [z,show 2^13=8192 by decide] at y;omega
#print axioms residue3
end ReturnRise

namespace ReturnRise
open CrossScale Clock24 GateTest FloorRoot StableEntry GuardPair

theorem duration {a v R i k h q : Nat} (pa : 0<a) (ua : a%3≠0) (g : Guard a a) (site : Hits v a)
    (f : Exact a v R) (l : i<R) (e : run v i+1=2^k*q)
    (d : run (run v i) k=2^h*a) : R=i+k+h := by
  have p : run v (i+k+h)=a := by rw [shifted,shifted v i,d,PrimitiveRoots.halve]
  have hi : R≤i+k+h := Nat.le_of_not_gt fun m => f.2 _ m p
  have t : a≤run v i := by
    obtain ⟨s,b⟩ := site
    have u : v%3≠0 := by
      exact b ▸ GateTest.unit a s ua
    exact g (s+i) _ 0 (GateTest.unit _ _ u) (by rw [shifted a s,b];rfl)
  have lo : i+k≤R := by
    apply Nat.le_of_not_gt
    intro m
    have z := GuardImpostor.climb (a:=run v i) (t:=R-i)
      (Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega : R-i≤k)) ⟨q,e⟩)
    rw [← shifted,Nat.add_sub_of_le (by omega),f.1] at z
    have s : 2^(R-i)<3^(R-i) := by
      obtain ⟨n,w⟩ : ∃ n, R-i=n+1 := ⟨R-i-1,by omega⟩
      rw [w,Nat.pow_succ,Nat.pow_succ]
      have := Nat.pow_le_pow_left (by decide : 2≤3) n
      have : 0<2^n := Nat.pow_pos (by decide)
      omega
    exact Nat.not_lt_of_ge (Nat.le_of_eq z.symm) (Nat.lt_of_lt_of_le
      (Nat.mul_lt_mul_of_pos_right s (by omega : 0<a+1)) (Nat.mul_le_mul_left _ (by omega)))
  have y := (MinLanding.descend (a:=a) (j:=h) (l:=0) pa (by omega)).2.2
  by_cases x : R=i+k+h
  · exact x
  have z := y (R-(i+k)) (by omega)
  rw [Nat.pow_zero,Nat.one_mul,← d,← shifted,← shifted] at z
  rw [show i+(k+(R-(i+k)))=R by omega,f.1] at z
  omega

theorem lockedTail {a R i k h q : Nat} (ua : a%3≠0) (g : Guard a a)
    (f : Exact a (T (T a)) R) (l : i<R)
    (e : run (T (T a)) i+1=2^(k+2)*q)
    (d : run (run (T (T a)) i) (k+2)=2^h*a) :
    R=i+(k+2)+h ∧ 3≤h ∧ (h%2=1 ∨ h%6=4) ∧
      4*3^(k+2)<3*2^(R-i) := by
  have z := duration (by omega) ua g (show Hits (T (T a)) a from ⟨2,rfl⟩) f l e d
  have b : Hits (run (T (T a)) i) a := ⟨2+i,by rw [shifted];rfl⟩
  have y := residue g e d
  have hi : 2≤h := by
    apply Nat.le_of_not_gt
    intro hh
    have t := RiseClock.climb e
    rw [d,show h=1 by omega,Nat.pow_add,show (3:Nat)^2=9 by decide,
      Nat.mul_comm _ 9,Nat.mul_assoc] at t
    have u := g (2+i) _ 0 (GateTest.unit a (2+i) ua) rfl
    rw [shifted] at u
    change a≤run (T (T a)) i at u
    rw [Nat.pow_add,show (2:Nat)^2=4 by decide,Nat.mul_comm _ 4,Nat.mul_assoc] at e
    have := Nat.mul_le_mul_right q (Nat.pow_le_pow_left (by decide : 2≤3) k)
    omega
  obtain ⟨r,rfl⟩ : ∃ r,h=r+2 := ⟨h-2,by omega⟩
  refine ⟨z,by omega,y,?_⟩
  rw [show R-i=k+2+(r+2) by omega]
  exact terminal g b e d

theorem excluded {a R i q : Nat} (ua : a%3≠0) (g : Guard a a)
    (f : Exact a (T (T a)) R) (l : i<R)
    (e : run (T (T a)) i+1=2^5*q)
    (d : run (run (T (T a)) i) 5=2^3*a) : False := by
  obtain ⟨h,_,_,w⟩ := lockedTail (k:=3) ua g f l e d
  rw [show R-i=8 by omega] at w
  omega
#print axioms duration
#print axioms lockedTail
#print axioms excluded
end ReturnRise
