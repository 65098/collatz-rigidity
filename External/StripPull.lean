-- Lean 4.30.0-rc2. Pull an oriented exact line back to integer source constants.
import StripFiber
import JointClock
namespace StripPull
open CrossScale Clock24 IslandRestart IslandLadder StripIntercept GateTest
open OddCharge WordCover

def offset (x i : ℕ) : ℤ := (loss x i : ℤ)
def intercept (d b y z : ℕ) : ℤ := 2^d*(z:ℤ)-3^b*(y:ℤ)

theorem affine {x i s y : ℕ} (e : run x i=y) (m : odds x i=s) :
    2^i*(y:ℤ)=3^s*(x:ℤ)+offset x i := by
  have t := Nat.add_sub_of_le (ordered x i)
  change base x i+loss x i=top x i at t
  unfold base top at t
  rw [e,m] at t
  unfold offset;exact_mod_cast t.symm

theorem line {d b y z Y Z : ℕ} (e : sameLine d b y z Y Z) :
    intercept d b y z = intercept d b Y Z := by
  unfold intercept
  rw [sub_eq_sub_iff_add_eq_add]
  unfold sameLine at e
  exact_mod_cast e

theorem clean {d b y z : ℕ} (p : Different y z) (Y : ℕ) (m : odds Y d=b) :
    intercept d b y z ≠ offset Y d := by
  intro r
  apply forbidden p Y m
  have v : (2:ℤ)^d*z+3^b*Y = 2^d*run Y d+3^b*y := by
    unfold intercept at r
    linarith only [r,affine (y:=run Y d) rfl m]
  unfold sameLine
  exact_mod_cast v

structure Link (D i d a b x X y z : ℕ) : Prop where
  firstL : First D x i
  firstR : First D X (i+d)
  left : run x i=y
  right : run X (i+d)=z
  oddL : odds x i=a
  oddR : odds X (i+d)=a+b

theorem pull {D i d a b x X y z : ℕ} (p : Link D i d a b x X y z) :
    offset X (i+d)-3^b*offset x i =
      2^i*intercept d b y z - 3^(a+b)*((X:ℤ)-x) := by
  have r := affine p.right p.oddR
  rw [pow_add 2,pow_add 3] at r
  have l := congrArg (fun z : ℤ => 3^b*z) (affine p.left p.oddL)
  unfold intercept
  rw [pow_add 3]
  linarith only [r,l]

theorem coupled {D i d a b x X y z u U v w : ℕ} (p : Link D i d a b x X y z)
    (q : Link D i d a b u U v w) (e : sameLine d b y z v w)
    (g : (X:ℤ)-x=(U:ℤ)-u) :
    offset X (i+d)-offset U (i+d)=3^b*(offset x i-offset u i) := by
  have k := pull p
  rw [line e,g] at k
  linarith only [k,pull q]

theorem residue {D i d a b x X y z u U v w : ℕ} (p : Link D i d a b x X y z)
    (q : Link D i d a b u U v w) (e : sameLine d b y z v w)
    (g : (X:ℤ)-x=(U:ℤ)-u) :
    (3:ℤ)^b ∣ offset X (i+d)-offset U (i+d) :=
  ⟨_,coupled p q e g⟩

theorem strict {D i d a b x X y z : ℕ} (p : Link D i d a b x X y z)
    (f : Different y z) (Y : ℕ) (m : odds Y d=b) :
    offset X (i+d)-3^b*offset x i+3^(a+b)*((X:ℤ)-x) ≠ 2^i*offset Y d := by
  rw [pull p,sub_add_cancel]
  exact fun l => clean f Y m (mul_left_cancel₀ (by positivity : (2:ℤ)^i≠0) l)

theorem lock {D i d a b x X y z u U v w : ℕ} (p : Link D i d a b x X y z)
    (q : Link D i d a b u U v w) (e : sameLine d b y z v w)
    (r : x%2^i=u%2^i) :
    x%2^(i+d)=u%2^(i+d) := by
  have aux {x X y z u U v w : ℕ} (p : Link D i d a b x X y z)
      (q : Link D i d a b u U v w) (e : sameLine d b y z v w)
      (r : x%2^i=u%2^i) (l : x≤u) :
      x%2^(i+d)=u%2^(i+d) := by
    obtain ⟨t,j⟩ := (Nat.modEq_iff_dvd' l).mp r
    have r0 := (DeepFork.shadow x t i).2
    rw [show x+2^i*t=u by omega,q.left,p.left,p.oddL] at r0
    have h := rigid e
    have m := (Nat.modEq_iff_dvd' (by omega : y≤v)).mp h
    rw [r0,Nat.add_sub_cancel_left] at m
    have c : Nat.Coprime (2^d) (3^a) := ((by decide : Nat.Coprime 2 3).pow_left _).pow_right _
    obtain ⟨s,t'⟩ := c.dvd_of_dvd_mul_left m
    apply (Nat.modEq_iff_dvd' l).mpr
    exact ⟨s,by rw [j,t',pow_add,mul_assoc]⟩
  rcases le_total x u with l|l
  · exact aux p q e r l
  exact (aux q p (Eq.symm e) r.symm l).symm
#print axioms pull
#print axioms strict
#print axioms coupled
#print axioms lock
end StripPull
