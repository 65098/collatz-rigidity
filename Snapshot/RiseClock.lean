-- Lean 4.19 / 4.30.0-rc2. A collision after an arbitrary initial ascent.
import GuardSwitch
import GuardImpostor
namespace RiseClock
open CrossScale Clock24 StableEntry GuardSwitch

def Row (r d v : Nat) :=
  0<v ∧ run (3^r*v-1) d=run (v-1) d ∧ odds (3^r*v-1) d+r=odds (v-1) d
instance (r d v : Nat) : Decidable (Row r d v) := by unfold Row;infer_instance

theorem extend {r d v V : Nat} (c : Row r d v) (m : V%2^d=v) :
    run (3^r*V-1) d=run (V-1) d := by
  obtain ⟨p,e,s⟩ := c
  let n := V/2^d
  have eq : V=v+2^d*n := by rw [← m];exact (Nat.mod_add_div ..).symm
  have l : 0<3^r*v := Nat.mul_pos (Nat.pow_pos (by decide)) p
  have a : V-1=(v-1)+2^d*n := by omega
  have b : 3^r*V-1=(3^r*v-1)+2^d*(3^r*n) := by
    rw [eq,Nat.mul_add,Nat.mul_left_comm (3^r) (2^d)];omega
  rw [a,b,(DeepFork.shadow _ _ d).2,(DeepFork.shadow (v-1) n d).2,e,← s,
    Nat.pow_add,Nat.mul_assoc]

theorem climb {k a q : Nat} (h : a+1=2^k*q) : run a k+1=3^k*q := by
  have p := GuardImpostor.climb (a:=a) (t:=k) ⟨q,h⟩
  rw [h,Nat.mul_left_comm] at p
  exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) p

theorem witness {h r d v a q : Nat} (o : 0<r) (e : a+1=2^(h+(r+1))*q)
    (c : Row r d v) (m : (3^(h+1)*q)%2^d=v) :
    ∃ y, y+1=3*(2^h*q) ∧ y<a ∧ y%3≠0 ∧ run y (h+d)=run a (h+(r+1)+d) := by
  have p : 0<q := by by_cases b : q=0; · simp [b] at e
                     omega
  have z : 0<2^h*q := Nat.mul_pos (Nat.pow_pos (by decide)) p
  let y := 3*(2^h*q)-1
  have w : y+1=2^h*(3*q) := by rw [Nat.mul_left_comm];unfold y;omega
  have u : 4≤2^(r+1) := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 2≤r+1)
  have b := Nat.mul_le_mul_right (2^h*q) u
  have l : 4*(2^h*q)≤a+1 := by
    rw [e,Nat.pow_add,Nat.mul_comm (2^h) (2^(r+1)),Nat.mul_assoc];exact b
  refine ⟨y,by unfold y;omega,by unfold y;omega,by unfold y;omega,?_⟩
  have f := climb w
  have t := climb e
  rw [show h+(r+1)=r+(h+1) by omega,Nat.pow_add,Nat.mul_assoc] at t
  rw [← Nat.mul_assoc,← Nat.pow_succ] at f
  have f' : run y h+1=3^(h+1)*q := f
  rw [shifted,shifted a,show run y h=3^(h+1)*q-1 by omega,
      show run a (h+(r+1))=3^r*(3^(h+1)*q)-1 by
        rw [show h+(r+1)=r+(h+1) by omega];omega]
  exact (extend c m).symm

theorem reject {h r d v a q : Nat} (o : 0<r) (e : a+1=2^(h+(r+1))*q)
    (c : Row r d v) (m : (3^(h+1)*q)%2^d=v) :
    Collision a ∧ ¬Check a (h+(r+1)+d) := by
  obtain ⟨y,_,l,u,p⟩ := witness o e c m
  exact ⟨⟨y,_,_,l,u,p⟩,fun t => t y l u _ (by omega) _ (Nat.le_refl _) p⟩

-- The first row uses only two even steps after the odd run.
theorem short : Row 1 2 3 := by decide
theorem more : Row 1 8 185 ∧ Row 1 9 121 ∧ Row 1 9 237 ∧
    Row 1 10 473 ∧ Row 1 10 761 ∧ Row 1 10 877 := by decide
theorem far : Row 3 14 7293 ∧ Row 3 14 10417 := by decide

-- These two rows give a true distance-seven gain. At the same deadline
-- the distance-one competitor has a strictly higher endpoint.
theorem separate {V v : Nat} (q : V%2^14=v) (b : v=7293 ∨ v=10417) :
    run (27*V-1) 14 < run (9*V-1) 14 := by
  let n := V/2^14
  have g : V=v+2^14*n := by rw [← q];exact (Nat.mod_add_div ..).symm
  have f (k : Nat) (l : 0<k) :
      run (k*V-1) 14=run (k*v-1) 14+3^odds (k*v-1) 14*(k*n) := by
    have t := Nat.mul_pos l (show 0<v by omega)
    have e : k*V-1=(k*v-1)+2^14*(k*n) := by
      rw [g,Nat.mul_add,Nat.mul_left_comm k (2^14)];omega
    rw [e,(DeepFork.shadow _ _ 14).2]
  rw [f 27 (by decide),f 9 (by decide)]
  have h : run (27*v-1) 14<run (9*v-1) 14 ∧
      3^odds (27*v-1) 14*27≤3^odds (9*v-1) 14*9 := by
    rcases b with rfl|rfl <;> decide
  rw [← Nat.mul_assoc,← Nat.mul_assoc]
  exact Nat.add_lt_add_of_lt_of_le h.1 (Nat.mul_le_mul_right _ h.2)
#print axioms witness
#print axioms reject
#print axioms far
#print axioms separate
end RiseClock
