-- Lean 4.19 and 4.30.0-rc2. Independent positive-density progressions.
import RiseLift
namespace RiseFamilies
open CrossScale Clock24 GuardSwitch RiseReturn RiseLift

def Exact (a t : Nat) := Check a (t-1) ∧ ¬Check a t ∧ ¬StableEntry.Guard a a
def line (a t n : Nat) := a+6^t*n

theorem lift {a h r d q v : Nat} (o : 0<r) (e : a+1=2^(h+(r+1))*q)
    (p : RiseClock.Row r d v) (w : (3^(h+1)*q)%2^d=v)
    (f : test a (6^(h+(r+1)+d)) (h+(r+1)+d-1) a (6^(h+(r+1)+d)) (h+(r+1)+d-1)=true)
    (n : Nat) : Exact (line a (h+(r+1)+d) n) (h+(r+1)+d) := by
  let j := h+(r+1)
  let m := 3^(j+d)*n
  have z : line a (j+d) n+1=2^j*(q+2^d*m) := by
    unfold line m
    rw [Nat.add_right_comm, e,show 6=2*3 by decide,Nat.mul_pow,Nat.pow_add 2 j d,
        Nat.mul_add]
    unfold j
    ac_rfl
  have s : (3^(h+1)*(q+2^d*m))%2^d=v := by
    rw [Nat.mul_add, Nat.mul_left_comm (3^(h+1)) (2^d), Nat.add_mul_mod_self_left,w]
  have b := (RiseClock.reject o z p s).2
  exact ⟨sound f n,b,fun g => b (pass.mp g _)⟩

set_option maxRecDepth 65536
set_option maxHeartbeats 16000000
theorem first (n : Nat) : Exact (line 1084415 23 n) 23 :=
  lift (h:=8) (by decide : 0<1) (q:=1059) rfl
    (by decide +kernel : RiseClock.Row 1 13 3849) (by decide +kernel) (by decide +kernel) n
theorem second (n : Nat) : Exact (line 22851583 25 n) 25 :=
  lift (h:=10) (by decide : 0<1) (q:=5579) rfl
    (by decide +kernel : RiseClock.Row 1 13 3849) (by decide +kernel) (by decide +kernel) n
theorem twice (n : Nat) : Exact (line 219201535 28 n) 28 :=
  lift (h:=12) (by decide : 0<1) (q:=13379) rfl
    (by decide +kernel : RiseClock.Row 1 14 3129) (by decide +kernel) (by decide +kernel) n
theorem far (n : Nat) : Exact (line 745471999 30 n) 30 :=
  lift (h:=12) (by decide : 0<3) (q:=11375) rfl
    RiseClock.far.1 (by decide +kernel) (by decide +kernel) n
theorem fourth (n : Nat) : Exact (line 973635583 31 n) 31 :=
  lift (h:=13) (by decide : 0<1) (q:=29713) rfl
    (by decide +kernel : RiseClock.Row 1 16 34569) (by decide +kernel) (by decide +kernel) n
#print axioms first
#print axioms second
#print axioms twice
#print axioms far
#print axioms fourth
end RiseFamilies
