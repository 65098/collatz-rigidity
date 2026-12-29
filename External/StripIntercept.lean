-- Lean 4.30.0-rc2. Exact arithmetic exclusion on an affine fiber.
import StripLines
namespace StripIntercept
open CrossScale Clock24 WordCover GateTest

def sameLine (a b y z Y Z : ℕ) := 2^a*z+3^b*Y = 2^a*Z+3^b*y
def booked (a b k y z : ℕ) :=
  run y (a+k)=run z k ∧ odds y (a+k)=b+odds z k
def Different (y z : ℕ) := ¬(Converges y ↔ Converges z)

theorem shift {a b k y z : ℕ} (t : ℕ) : booked a b k (y+2^(a+k)*t) (z+2^k*(3^b*t)) ↔
    booked a b k y z := by
  unfold booked
  have v := DeepFork.shadow y t (a+k)
  have w := DeepFork.shadow z (3^b*t) k
  rw [v.1,v.2,w.1,w.2]
  apply and_congr_left
  intro e
  rw [e,pow_add,show 3^b*3^odds z k*t=3^odds z k*(3^b*t) by ring]
  exact Nat.add_right_cancel_iff

theorem fiber {a b k y z Y Z : ℕ} (e : sameLine a b y z Y Z)
    (r : y%2^(a+k)=Y%2^(a+k)) :
    booked a b k y z ↔ booked a b k Y Z := by
  have f {y z Y Z} (l : y≤Y) (p : sameLine a b y z Y Z)
      (u : y%2^(a+k)=Y%2^(a+k)) : booked a b k y z ↔ booked a b k Y Z := by
    obtain ⟨t,g⟩ := (Nat.modEq_iff_dvd' l).mp u
    have j : Y=y+2^(a+k)*t := by omega
    have i : Z=z+2^k*(3^b*t) := by
      apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos a)
      unfold sameLine at p
      rw [j,pow_add] at p
      apply Nat.add_right_cancel (m:=3^b*y)
      exact p.symm.trans (by ring)
    rw [i,j,shift]
  rcases le_total y Y with l|l
  · exact f l e r
  exact (f l (Eq.symm e) r.symm).symm

theorem rigid {a b y z Y Z : ℕ} (e : sameLine a b y z Y Z) :
    y%2^a=Y%2^a := by
  have c : Nat.Coprime (2^a) (3^b) := ((by decide : Nat.Coprime 2 3).pow_left _).pow_right _
  have t {y z Y Z} (l : y≤Y) (p : sameLine a b y z Y Z) : y%2^a=Y%2^a := by
    unfold sameLine at p
    have q := Nat.mul_le_mul_left (3^b) l
    have v : z≤Z := Nat.le_of_mul_le_mul_left (by omega : 2^a*z≤2^a*Z) (Nat.two_pow_pos _)
    apply (Nat.modEq_iff_dvd' l).mpr
    apply c.dvd_of_dvd_mul_left
    refine ⟨Z-z,?_⟩
    rw [Nat.mul_sub,Nat.mul_sub];omega
  rcases le_total y Y with l|l
  · exact t l e
  exact (t l (Eq.symm e)).symm

theorem never {y z : ℕ} (c : Different y z) (i j : ℕ) : run y i≠run z j := by
  intro e
  apply c
  change (∃ n, run y n=1) ↔ ∃ n, run z n=1
  rw [reach y i,reach z j,e]

theorem excluded {a b k y z Y Z : ℕ} (c : Different y z) (e : sameLine a b y z Y Z)
    (r : y%2^(a+k)=Y%2^(a+k)) : ¬booked a b k Y Z :=
  fun f => never c _ _ ((fiber e r).mpr f).1

theorem forbidden {a b y z : ℕ} (c : Different y z) (Y : ℕ) (w : odds Y a=b) :
    ¬sameLine a b y z Y (run Y a) := by
  intro e
  have p := excluded (k:=0) c e (by simpa using rigid e)
  exact p (by simp [booked,run,odds,w])

theorem lookup (a b y z : ℕ) :
    (∃ Y, odds Y a=b ∧ sameLine a b y z Y (run Y a)) ↔ booked a b 0 y z := by
  constructor
  · rintro ⟨Y,w,e⟩
    exact (fiber (k:=0) e (by simpa using rigid e)).mpr (by simp [booked,run,odds,w])
  · simp [booked,run,odds]
    intro e f
    exact ⟨y,f,by rw [← e];rfl⟩

#print axioms fiber
#print axioms forbidden
#print axioms lookup
end StripIntercept
