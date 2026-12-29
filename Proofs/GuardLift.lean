import DeepFork
import GuardSwitch

namespace GuardLift
open CrossScale Clock24 GuardSwitch

def step (t r : Nat) := 2^t*3^r

theorem residue (x t r m : Nat) :
    (x+step t (r+1)*m)%3=x%3 := by
  have e : step t (r+1)*m = (2^t*3^r*m)*3 := by
    unfold step
    rw [Nat.pow_succ]
    ac_rfl
  rw [e]
  omega

/-- Any two exponents giving the same translated endpoint work. -/
theorem lift {a y i t r s : Nat} (e : run y i=run a t)
    (balance : odds y i+r=odds a t+s) (m : Nat) :
    run (y+step i r*m) i=run (a+step t s*m) t := by
  unfold step
  rw [Nat.mul_assoc, Nat.mul_assoc (2^t), (DeepFork.shadow _ _ _).2,
      (DeepFork.shadow a _ _).2, e, ← Nat.mul_assoc, ← Nat.mul_assoc,
      ← Nat.pow_add, ← Nat.pow_add, balance]

/-- Cancel k common factors of three. The last factor on the witness side
keeps it a unit, even when the initial witness is close to the root. -/
theorem progression {a y i t k : Nat} (e : run y i=run a t)
    (p : k≤odds a t) (q : k≤odds y i) (m : Nat) :
    let Y := y+step i (odds a t-k+1)*m
    let A := a+step t (odds y i-k+1)*m
    run Y i=run A t ∧ Y%3=y%3 ∧ A%3=a%3 := by
  exact ⟨lift e (by omega) m,residue _ _ _ _,residue _ _ _ _⟩

theorem reject {a y i t r s : Nat} (lt : y<a) (u : y%3≠0)
    (e : run y i=run a t) (balance : odds y i+(r+1)=odds a t+s)
    (le : step i (r+1)≤step t s) (m : Nat) :
    ¬Check (a+step t s*m) (max i t) := by
  intro c
  have h := Nat.mul_le_mul_right m le
  exact c (y+step i (r+1)*m) (by omega) (by rw [residue];exact u)
    i (by omega) t (by omega) (lift e balance m)

theorem reduced {a y i t : Nat} (lt : y<a) (u : y%3≠0)
    (e : run y i=run a t)
    (le : step i (odds a t-odds y i+1)≤step t (odds y i-odds a t+1)) (m : Nat) :
    ¬Check (a+step t (odds y i-odds a t+1)*m) (max i t) :=
  reject lt u e (by omega) le m

theorem full {a y i t : Nat} (lt : y<a) (u : y%3≠0)
    (e : run y i=run a t)
    (le : step i (odds a t+1)≤step t (odds y i+1)) (m : Nat) :
    ¬Check (a+step t (odds y i+1)*m) (max i t) :=
  reject lt u e (by omega) le m

set_option maxRecDepth 8192 in
/-- The four witnesses from GuardTwelve have a two-step time gap and
one more odd step on the root side. Check the finite collisions directly. -/
theorem four (m : Nat) :
    ¬Check (35839+12582912*m) 22 ∧
    ¬Check (835583+201326592*m) 26 ∧
    ¬Check (59899903+1610612736*m) 29 ∧
    ¬Check (503840767+6442450944*m) 31 := by
  exact ⟨reject (a:=35839) (y:=26879) (i:=20) (t:=22) (r:=1) (s:=1)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) m,
    reject (a:=835583) (y:=626687) (i:=24) (t:=26) (r:=1) (s:=1)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) m,
    reject (a:=59899903) (y:=44924927) (i:=27) (t:=29) (r:=1) (s:=1)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) m,
    reject (a:=503840767) (y:=377880575) (i:=29) (t:=31) (r:=1) (s:=1)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) m⟩

set_option maxRecDepth 8192 in
/-- Here the witness already has a factor of 27 in its step. This allows
a root step of 2^39 when the root residue need not be fixed. -/
theorem first39 (m : Nat) :
    run (1811939327+463856467968*m) 34=run (2147483647+549755813888*m) 39 ∧
    ¬Check (2147483647+549755813888*m) 39 := by
  have e : run 1811939327 34=run 2147483647 39 := by decide +kernel
  have b : odds 1811939327 34+3=odds 2147483647 39+0 := by decide +kernel
  exact ⟨lift (r:=3) (s:=0) e b m,
    reject (r:=2) (s:=0) (by decide) (by decide) e b (by decide) m⟩

theorem first39Unit (m : Nat) :
    (2147483647+1649267441664*m)%3=1 ∧
    ¬Check (2147483647+1649267441664*m) 39 := by
  have k := (first39 (3*m)).2
  rw [← Nat.mul_assoc] at k
  exact ⟨by omega,k⟩

end GuardLift
