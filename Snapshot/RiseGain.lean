-- Lean 4.19 / 4.30.0-rc2. An extra factor two at any delayed successful comparison.
import RiseReturn
namespace RiseGain
open CrossScale Clock24 GuardSwitch StableEntry RiseReturn FloorRoot

def Match (r d v : Nat) := run (v-1) d=run (3^r*v-1) d

-- The lower competitor can itself be joined at the very same end time.
theorem extra {r d w : Nat} (p : Match r d (3*w)) (s : 3*w%4=1)
    (l : 2≤d) : Match (r+1) d w := by
  have t := later (start (v:=w) (by omega)).1 l
  unfold Match at *
  rw [Nat.pow_succ,Nat.mul_assoc]
  exact t.trans p

theorem direct {a q k r d : Nat} (e : a+1=2^(k+(r+1))*q) (o : 0<r)
    (p : Match r d (3^(k+1)*q)) :
    ∃ y, 2^(r+1)*(y+1)=3*(a+1) ∧ y<a ∧ y%3≠0 ∧
      run y (k+d)=run a (k+(r+1)+d) := by
  have z : 0<q := by by_cases n : q=0; · simp [n] at e
                     omega
  have q0 : 0<2^k*q := Nat.mul_pos (Nat.pow_pos (by decide)) z
  let y := 3*(2^k*q)-1
  have b : y+1=2^k*(3*q) := by rw [Nat.mul_left_comm];unfold y;omega
  have v := RiseClock.climb b
  rw [← Nat.mul_assoc,← Nat.pow_succ] at v
  have v0 : run y k+1=3^(k+1)*q := v
  have a0 : run a (k+(r+1))+1=3^r*(3^(k+1)*q) := by
    rw [RiseClock.climb e,show k+(r+1)=r+(k+1) by omega,Nat.pow_add,Nat.mul_assoc]
  have f : 2^(r+1)*(y+1)=3*(a+1) := by
    rw [b,e,Nat.pow_add 2 k (r+1)];ac_rfl
  have w := Nat.mul_le_mul_right (y+1)
    (Nat.pow_le_pow_right (by decide : 0<2) (by omega : 2≤r+1))
  rw [f,show (2:Nat)^2=4 by decide] at w
  refine ⟨y,f,by omega,by unfold y;omega,?_⟩
  rw [shifted,shifted a,show run y k=3^(k+1)*q-1 by omega,
    show run a (k+(r+1))=3^r*(3^(k+1)*q)-1 by omega]
  exact p

theorem gain {a q h r d : Nat} (e : a+1=2^(h+(r+2))*q)
    (p : Match r d (3^(h+2)*q)) (s : 3^(h+2)*q%4=1) (l : 2≤d) :
    ∃ y, 2^(r+2)*(y+1)=3*(a+1) ∧ y<a ∧ y%3≠0 ∧
      run y (h+d)=run a (h+(r+2)+d) := by
  rw [show (3:Nat)^(h+2)=3*3^(h+1) by rw [Nat.pow_succ'],Nat.mul_assoc] at p s
  exact direct (r:=r+1) e (by omega) (extra p s l)

-- StableEntry.Guard applies also when b merely coalesces with a.
theorem toll {a b q h r d : Nat} (g : Guard a a)
    (co : ∃ i t, run b i=run a t)
    (e : b+1=2^(h+(r+2))*q)
    (p : Match r d (3^(h+2)*q)) (s : 3^(h+2)*q%4=1) (l : 2≤d) :
    2^(r+2)*(a+1)≤3*(b+1) := by
  obtain ⟨i,t,u⟩ := co
  obtain ⟨y,f,_,v,z⟩ := gain e p s l
  have r := g (t+(h+(r+2)+d)) y (h+d+i) v
    (by rw [shifted,shifted a,u.symm,z,← shifted,← shifted,Nat.add_comm])
  rw [← f]
  exact Nat.mul_le_mul_left _ (by omega)

theorem far {a b q h : Nat} (g : Guard a a)
    (co : ∃ i t, run b i=run a t)
    (e : b+1=2^(h+5)*q)
    (s : (3^(h+2)*q)%2^14=7293 ∨ (3^(h+2)*q)%2^14=10417) :
    32*(a+1)≤3*(b+1) := by
  have u : Match 3 14 (3^(h+2)*q) := by
    rcases s with w|w
    · exact (RiseClock.extend RiseClock.far.1 w).symm
    · exact (RiseClock.extend RiseClock.far.2 w).symm
  exact toll g co e u (by rw [show (2:Nat)^14=16384 by decide] at s;omega) (by decide)

#print axioms extra
#print axioms gain
#print axioms toll
#print axioms far
end RiseGain
