-- Lean 4.19 / 4.30-rc2. GuardTreeTest + RiseClock.
import GuardTreeTest
import RiseClock
namespace GuardTwelve
open GuardSwitch CrossScale Clock24 GuardTreeTest StableEntry

theorem row : RiseClock.Row 1 12 777 := by decide +kernel

-- Use the actual height of the first even site, without the quotient q.
theorem reject {a n q : Nat} (e : a+1=2^(n+2)*q)
    (h : run a (n+2)%4096=2330) :
    (∃ y, 4*(y+1)=3*(a+1) ∧ y<a ∧ y%3≠0 ∧ run y (n+12)=run a (n+14)) ∧
    ¬Check a (n+14) := by
  have z := RiseClock.climb e
  rw [Nat.pow_succ',Nat.mul_assoc] at z
  have u : (3^(n+1)*q)%2^12=777 := by omega
  obtain ⟨y,b,l,v,k⟩ := RiseClock.witness (h:=n) (by decide : 0<1) e row u
  refine ⟨⟨y,?_,l,v,k⟩,fun c => c y l v (n+12) (by omega) (n+14) (Nat.le_refl _) k⟩
  rw [e,b,Nat.pow_add,show (2:Nat)^2=4 by decide];ac_rfl

def Exact (a n : Nat) :=
  Check a a.log2 ∧ Check a (n+11) ∧ ¬Check a (n+12) ∧ ¬Guard a a

theorem certify (a k q : Nat) (e : a+1=2^(k+2)*q)
    (h : run a (k+2)%4096=2330) (l : a.log2≤k+13)
    (s : scan a (k+13) (k+13)=true) : Exact a (k+2) := by
  have c := verify _ _ s
  have f := (reject e h).2
  exact ⟨fun y b u i j t v => c y b u i (Nat.le_trans j l) t (Nat.le_trans v l),
    c,f,fun g => f (pass.mp g _)⟩

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
theorem four :
    (35839%36=19 ∧ Check 35839 (Nat.log2 35839) ∧ ¬Check 35839 22) ∧
    (835583%36=23 ∧ Exact 835583 14) ∧
    (59899903%36=7 ∧ Exact 59899903 17) ∧
    (503840767%36=31 ∧ Exact 503840767 19) := by
  exact ⟨⟨by decide, (by have h := verify 35839 15 (by decide +kernel);exact fun y b u i j t v => h y b u i (Nat.le_trans j (Nat.le_of_lt_succ ((Nat.log2_lt (by decide : 35839≠0)).mpr (by decide : 35839<2^16)))) t (Nat.le_trans v (Nat.le_of_lt_succ ((Nat.log2_lt (by decide : 35839≠0)).mpr (by decide : 35839<2^16))))),
    (reject (a:=35839) (n:=8) (q:=35) rfl (by decide +kernel)).2⟩,
    ⟨by decide,certify _ 12 51 rfl (by decide +kernel) (by apply Nat.le_of_lt_succ;apply (Nat.log2_lt (by decide)).mpr;decide) (by decide +kernel)⟩,
    ⟨by decide,certify _ 15 457 rfl (by decide +kernel) (by apply Nat.le_of_lt_succ;apply (Nat.log2_lt (by decide)).mpr;decide) (by decide +kernel)⟩,
    ⟨by decide,certify _ 17 961 rfl (by decide +kernel) (by apply Nat.le_of_lt_succ;apply (Nat.log2_lt (by decide)).mpr;decide) (by decide +kernel)⟩⟩
#print axioms reject
#print axioms four
end GuardTwelve
