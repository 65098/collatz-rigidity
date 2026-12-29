-- Lean 4.19 / 4.30.0-rc2. A binary recursion using only natural numbers.
import SummitSlice
namespace SummitTree
open SummitSlice SummitResidue CrossScale Clock24 ChargeLanding
open PrimitiveRoots FloorUnion OddCharge WordCover Classical

structure Arm where
  x : Nat
  p : Nat

def val (a : Arm) (i : Nat) := a.x+3^a.p*i
def step (a : Arm) (b : Nat) : Arm := ⟨T (val a b),a.p+val a b%2⟩
def miss (u v : Arm) (m i : Nat) :=
  ¬(run (val u i) m=run (val v i) m ∧
    u.p+odds (val u i) m=v.p+odds (val v i) m)
noncomputable def weight (u v : Arm) (m : Nat) := tally (miss u v m) (2^m)

theorem valStep (a : Arm) (i b : Nat) :
    T (val a (2*i+b))=val (step a b) i ∧ val a (2*i+b)%2=val a b%2 := by
  have h : val a (2*i+b)=val a b+2*(3^a.p*i) := by
    unfold val;rw [Nat.mul_add,Nat.mul_left_comm];omega
  rw [h]
  have p := (DeepFork.shadow (val a b) (3^a.p*i) 1).2
  simp only [run,odds,Nat.zero_add,Nat.pow_one] at p
  refine ⟨?_,by omega⟩
  rw [p]
  unfold val step
  simp only [Nat.pow_add]
  unfold val;ac_rfl

theorem branch (u v : Arm) (m i b : Nat) :
    miss u v (m+1) (2*i+b) ↔ miss (step u b) (step v b) m i := by
  have e (a : Arm) : run (val a (2*i+b)) (m+1)=run (val (step a b) i) m ∧
      a.p+odds (val a (2*i+b)) (m+1)=(step a b).p+odds (val (step a b) i) m := by
    rw [Nat.add_comm m 1,shifted,splitOdds]
    simp only [run,odds,Nat.zero_add,(valStep a i b).1,(valStep a i b).2]
    exact ⟨trivial,(Nat.add_assoc ..).symm⟩
  unfold miss;rw [(e u).1,(e v).1,(e u).2,(e v).2]

theorem interleave (P : Nat → Prop) (N : Nat) :
    tally P (2*N)=tally (fun i => P (2*i+0)) N+tally (fun i => P (2*i+1)) N := by
  unfold tally
  induction N with
  | zero => rfl
  | succ n ih => rw [Nat.mul_succ,bill,bill,ih,bill,bill];simp only [Nat.add_zero];omega

theorem fork (u v : Arm) (m : Nat) :
    weight u v (m+1)=weight (step u 0) (step v 0) m + weight (step u 1) (step v 1) m := by
  have z (b : Nat) : (fun i => miss u v (m+1) (2*i+b))=miss (step u b) (step v b) m :=
    funext fun i => propext (branch u v m i b)
  unfold weight
  rw [Nat.pow_succ',interleave,z,z]

theorem base (u v : Arm) :
    weight u v 0=if u.x=v.x ∧ u.p=v.p then 0 else 1 := by
  simp [weight,tally,bill,bit,miss,run,odds,val]
  split <;> split <;> simp_all

theorem reduce (m i : Nat) : slice m i ↔ miss ⟨0,0⟩ ⟨1,2⟩ m i := by
  have a : run (16*i) 4=i ∧ odds (16*i) 4=0 := by
    have f : T (16*i)=8*i := by unfold T;split <;> omega
    have g : T (8*i)=4*i := by unfold T;split <;> omega
    have h : T (4*i)=2*i := by unfold T;split <;> omega
    have j : T (2*i)=i := by unfold T;split <;> omega
    constructor <;> simp only [run,odds,f,g,h,j] <;> omega
  have b : run (16*i+1) 4=9*i+1 ∧ odds (16*i+1) 4=2 := by
    have f : T (16*i+1)=24*i+2 := by unfold T;split <;> omega
    have g : T (24*i+2)=12*i+1 := by unfold T;split <;> omega
    have h : T (12*i+1)=18*i+2 := by unfold T;split <;> omega
    have j : T (18*i+2)=9*i+1 := by unfold T;split <;> omega
    constructor <;> simp only [run,odds,f,g,h,j] <;> omega
  unfold slice SummitResidue.Bad miss
  rw [Nat.add_comm m 4,shifted,shifted (16*i+1),splitOdds,splitOdds (16*i+1),a.1,a.2,b.1,b.2,
    show val ⟨0,0⟩ i=i by simp [val],show val ⟨1,2⟩ i=9*i+1 by simp [val,Nat.add_comm]]

theorem root (m : Nat) : tally (slice m) (2^m)=weight ⟨0,0⟩ ⟨1,2⟩ m := by
  rw [show slice m=miss ⟨0,0⟩ ⟨1,2⟩ m from funext fun i => propext (reduce m i)]
  rfl

theorem parent (u v : Arm) (m i : Nat) (h : miss u v (m+1) i) : miss u v m (i%2^m) := by
  rintro ⟨a,b⟩
  apply h
  have t (r : Arm) : run (val r i) m=run (val r (i%2^m)) m+3^(r.p+odds (val r (i%2^m)) m)*(i/2^m) ∧
      odds (val r i) m=odds (val r (i%2^m)) m := by
    have c : val r (i%2^m)+2^m*(3^r.p*(i/2^m))=val r i := by
      unfold val
      rw [Nat.mul_left_comm (2^m),Nat.add_assoc,← Nat.mul_add,Nat.mod_add_div]
    obtain ⟨f,g⟩ := DeepFork.shadow (val r (i%2^m)) (3^r.p*(i/2^m)) m
    rw [c] at f g
    rw [Nat.pow_add,Nat.mul_comm (3^r.p),Nat.mul_assoc]
    exact ⟨g,f⟩
  have e : run (val u i) m=run (val v i) m := by rw [(t u).1,(t v).1,a,b]
  rw [run,run,odds,odds,e,(t u).2,(t v).2,← Nat.add_assoc,← Nat.add_assoc,b]
  exact ⟨rfl,rfl⟩

theorem decay (m : Nat) (u v : Arm) : weight u v (m+1)≤2*weight u v m := by
  unfold weight
  apply sumCover _ _ (fun j i => i%2^m=j)
  · intro i _ h;exact ⟨_,Nat.mod_lt _ (Nat.two_pow_pos _),parent _ _ _ _ h,rfl⟩
  · intro j _ _
    apply cover _ (fun r i => i%2^m=j ∧ i/2^m=r)
    · intro i l p
      rw [Nat.pow_succ'] at l
      exact ⟨_,(Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr l,p,rfl⟩
    · rintro r _ i _ k _ ⟨a,b⟩ ⟨c,d⟩
      have p := Nat.mod_add_div i (2^m)
      have q := Nat.mod_add_div k (2^m)
      rw [a,b] at p
      rw [c,d] at q
      omega
#print axioms fork
#print axioms base
#print axioms root
#print axioms decay
end SummitTree
