-- Lean 4.19 / 4.30.0-rc2. Exact longRun-time recursions for one competitor.
import RiseExact
namespace RiseReturn
open CrossScale Clock24 GuardSwitch

def Join (v t : Nat) := run (v-1) t=run (3*v-1) t
def At (v t : Nat) := Join v t ∧ ∀ i<t, ¬Join v i

theorem later {v d t : Nat} (h : Join v d) (l : d≤t) : Join v t := by
  unfold Join at *
  rw [← Nat.add_sub_of_le l,shifted,shifted (3*v-1),h]

theorem start {v : Nat} (c : v%4=3) : At v 2 := by
  have l : run (v-1) 1=(v-1)/2 := by change T (v-1)=_;unfold T;split <;> omega
  have r : run (3*v-1) 1=(3*v-1)/2 := by change T (3*v-1)=_;unfold T;split <;> omega
  constructor
  · unfold Join
    change T (run (v-1) 1)=T (run (3*v-1) 1)
    rw [l,r]
    unfold T;split <;> (try split) <;> omega
  · intro i b g
    have y := later g (show i≤1 by omega)
    unfold Join at y
    rw [l,r] at y;omega

theorem back {v w d t : Nat} (e : Join v d ↔ Join w 0)
    (z : 0<w) (step : ∀ i, Join v (d+i) ↔ Join w i) (a : At w t) :
    At v (d+t) := by
  refine ⟨(step t).mpr a.1,?_⟩
  intro i l g
  by_cases b : i≤d
  · have p := e.mp (later g b)
    unfold Join at p;rw [run,run] at p;omega
  · exact a.2 (i-d) (by omega) ((step _).mp (by rwa [Nat.add_sub_of_le (by omega)]))

theorem evens {v k t : Nat} (z : 0<v) (a : At (3^k*v) t) :
    At (2^k*v) (k+t) := by
  have h : 0<2^k*v := Nat.mul_pos (Nat.pow_pos (by decide)) z
  have l := RiseClock.climb (a:=2^k*v-1) (k:=k) (q:=v) (by omega)
  have r := RiseClock.climb (a:=3*(2^k*v)-1) (k:=k) (q:=3*v)
    (by rw [Nat.mul_left_comm (2^k) 3];omega)
  rw [Nat.mul_left_comm (3^k) 3] at r
  have w (i : Nat) : Join (2^k*v) (k+i) ↔ Join (3^k*v) i := by
    unfold Join
    rw [shifted,shifted (3*(2^k*v)-1),show run (2^k*v-1) k=3^k*v-1 by omega,
      show run (3*(2^k*v)-1) k=3*(3^k*v)-1 by omega]
  exact back (w 0) (Nat.mul_pos (Nat.pow_pos (by decide)) z) w a

def Flip (b d c m : Nat) := 0<b ∧ 0<c ∧
  run (b-1) d+1=3*c ∧ run (3*b-1) d+1=c ∧
  odds (b-1) d=m+1 ∧ odds (3*b-1) d+1=m
instance (b d c m : Nat) : Decidable (Flip b d c m) := by unfold Flip;infer_instance

theorem flip {b d c m n t : Nat} (f : Flip b d c m) (a : At (c+3^m*n) t) :
    At (b+2^d*n) (d+t) := by
  obtain ⟨p,q,l,r,u,v⟩ := f
  let w := c+3^m*n
  have L : run (b+2^d*n-1) d=3*w-1 := by
    rw [show b+2^d*n-1=(b-1)+2^d*n by omega,(DeepFork.shadow _ _ d).2,
      u,Nat.pow_succ',Nat.mul_assoc]
    unfold w;omega
  have R : run (3*(b+2^d*n)-1) d=w-1 := by
    rw [show 3*(b+2^d*n)-1=(3*b-1)+2^d*(3*n) by rw [Nat.mul_add,Nat.mul_left_comm 3 (2^d)];omega,
      (DeepFork.shadow _ _ d).2,← Nat.mul_assoc,← Nat.pow_succ,show (odds (3*b-1) d).succ=m from v]
    unfold w;omega
  have s (i : Nat) : Join (b+2^d*n) (d+i) ↔ Join w i := by
    unfold Join;rw [shifted,shifted (3*(b+2^d*n)-1),L,R,eq_comm]
  exact back (s 0) (by unfold w;omega) s a

theorem rows : Flip 57 6 9 2 ∧ Flip 109 7 24 3 ∧ Flip 217 8 24 3 ∧
    Flip 221 9 36 4 ∧ Flip 265 9 15 3 ∧ Flip 429 9 69 4 ∧
    Flip 101 10 9 4 ∧ Flip 857 10 69 4 ∧ Flip 893 10 213 5 ∧ Flip 973 10 78 4 := by decide

theorem longRun {v j b : Nat} (e : v+7=2^(6+j)*b) (z : 0<b)
    (u : 3^(j+2)*b%4=3) : At v (6+(j+2)) := by
  have w : 0<2^j*b := Nat.mul_pos (Nat.pow_pos (by decide)) z
  let n := 2^j*b-1
  have eq : v=57+2^6*n := by
    rw [Nat.pow_add,Nat.mul_assoc,show (2:Nat)^6=64 by decide] at e
    unfold n;omega
  rw [eq]
  apply flip rows.1
  have a : 9+3^2*n=2^j*(9*b) := by
    rw [Nat.mul_left_comm (2^j) 9,show (3:Nat)^2=9 by decide];unfold n;omega
  rw [a]
  apply evens (by omega)
  apply start
  rwa [Nat.pow_add,Nat.mul_assoc,show (3:Nat)^2=9 by decide] at u

theorem clock {a h q t : Nat} (e : a+1=2^(h+2)*q)
    (u : At (3^(h+1)*q) t) : ∃ y, y+1=3*(2^h*q) ∧ y<a ∧ y%3≠0 ∧
      run y (h+t)=run a (h+2+t) ∧ ∀ i<h+t, run y i≠run a (i+2) := by
  have b : 0<q := by by_cases f : q=0; · simp [f] at e
                     omega
  have g : 0<2^h*q := Nat.mul_pos (Nat.pow_pos (by decide)) b
  let y := 3*(2^h*q)-1
  have k := RiseClock.climb e
  rw [show h+2=(h+1)+1 by omega,Nat.pow_succ',Nat.mul_assoc] at k
  have w := RiseClock.climb (a:=y) (k:=h) (q:=3*q)
    (by rw [Nat.mul_left_comm];unfold y;omega)
  rw [← Nat.mul_assoc,← Nat.pow_succ] at w
  have z : run y h+1=3^(h+1)*q := w
  have l : run a (h+2)+1=3*(3^(h+1)*q) := k
  have eq (i : Nat) : run y (h+i)=run a (h+2+i) ↔ Join (3^(h+1)*q) i := by
    unfold Join;rw [shifted,shifted a,show run y h=3^(h+1)*q-1 by omega,
      show run a (h+2)=3*(3^(h+1)*q)-1 by omega]
  rw [Nat.pow_add,Nat.mul_comm (2^h) (2^2),Nat.mul_assoc,show (2:Nat)^2=4 by decide] at e
  refine ⟨y,by unfold y;omega,by unfold y;omega,by unfold y;omega,(eq t).mpr u.1,?_⟩
  intro i hi p
  by_cases f : i≤h
  · have s := congrArg (fun x => run x (h-i)) p
    have d : run y h=run a (h+2) := by
      dsimp only at s
      rw [← shifted,← shifted,Nat.add_sub_of_le f,show i+2+(h-i)=h+2 by omega] at s
      exact s
    have x := Nat.mul_pos (Nat.pow_pos (by decide : 0<3) : 0<3^(h+1)) b
    omega
  · apply u.2 (i-h) (by omega)
    apply (eq _).mp
    rwa [Nat.add_sub_of_le (by omega),show h+2+(i-h)=i+2 by omega]

#print axioms flip
#print axioms rows
#print axioms longRun
#print axioms clock
end RiseReturn
