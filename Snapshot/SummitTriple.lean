-- Lean 4.19 / 4.30-rc2. SummitConflict, Proofs.SummitPacking.
import SummitConflict
import Proofs.SummitPacking
namespace SummitTripleLocal
open CrossScale Clock24 GuardSummit GuardSwitch GuardSparse GateTest FloorRoot StableEntry

def idx (k : Nat) := 1885+16384*k
def peak (n : Nat) := 3^n-1
theorem residue (k : Nat) : 3^(idx k)%2^16=51347 := by
  unfold idx
  induction k with
  | zero => decide +kernel
  | succ k ih =>
    rw [Nat.mul_succ,← Nat.add_assoc,Nat.pow_add,Nat.mul_mod,ih,
      show 3^16384%2^16=1 by decide +kernel]

set_option maxRecDepth 8192 in
theorem rows : RiseClock.Row 2 16 51347 ∧ RiseClock.Row 4 16 51347 := by decide +kernel

theorem meet (k : Nat) :
    run (peak (idx k)) 16=run (peak (idx k+2)) 16 ∧
    run (peak (idx k)) 16=run (peak (idx k+4)) 16 := by
  unfold peak
  rw [Nat.pow_add,Nat.pow_add 3 (idx k) 4,Nat.mul_comm (3^(idx k)) (3^2),
    Nat.mul_comm (3^(idx k)) (3^4)]
  exact ⟨(RiseClock.extend rows.1 (residue k)).symm,(RiseClock.extend rows.2 (residue k)).symm⟩

-- The first collision gives a shift valid on the entire later tail.
theorem cancel {a i j k D : Nat} (l : i+D≤j) (r : i+D≤k)
    (h : run a (i+D)=run a (j+D)) (e : run a (j+D)=run a (k+D)) :
    run a j=run a k := by
  have shift (s : Nat) (p : i+D≤s) : run a s=run a (s+(j-i)) := by
    have b := congrArg (fun v => run v (s-(i+D))) h
    change run (run a (i+D)) _=run (run a (j+D)) _ at b
    rwa [← shifted,← shifted,Nat.add_sub_of_le p,
      show j+D+(s-(i+D))=s+(j-i) by omega] at b
  have q := congrArg (fun v => run v (j-i-D)) e
  change run (run a (j+D)) _=run (run a (k+D)) _ at q
  rw [← shifted,← shifted,show j+D+(j-i-D)=j+(j-i) by omega,
    show k+D+(j-i-D)=k+(j-i) by omega] at q
  exact (shift j l).trans (q.trans (shift k r).symm)

theorem ordered {a i j k n m r : Nat} (g : 32≤n)
    (x : run a i=peak n) (y : run a j=peak m) (z : run a k=peak r)
    (l : i≤j) (h : i≤k) (p : peak n≠peak m) (q : peak n≠peak r)
    (s : peak m≠peak r) (u : run (peak n) 16=run (peak m) 16)
    (v : run (peak n) 16=run (peak r) 16) : False := by
  have b : i<j := Nat.lt_of_le_of_ne l (fun d => p (by rw [← x,← y,d]))
  have c : i<k := Nat.lt_of_le_of_ne h (fun d => q (by rw [← x,← z,d]))
  have w := SummitPacking.distance b (n:=n) (m:=m) x y
  have t := SummitPacking.distance c (n:=n) (m:=r) x z
  rw [← x,← y,← shifted,← shifted] at u
  rw [← x,← z,← shifted,← shifted] at v
  exact s (y.symm.trans ((cancel (by omega) (by omega) u (u.symm.trans v)).trans z))

theorem distinct {n m : Nat} (h : n<m) : peak n≠peak m := by
  have b := Nat.pow_le_pow_right (by decide : 0<3) h
  rw [Nat.pow_succ] at b
  have : 0<3^n := Nat.pow_pos (by decide)
  unfold peak;omega

theorem impossible {a : Nat} (k : Nat) (x : Hits (peak (idx k)) a)
    (y : Hits (peak (idx k+2)) a) (z : Hits (peak (idx k+4)) a) : False := by
  obtain ⟨i,b⟩ := x
  obtain ⟨j,c⟩ := y
  obtain ⟨l,d⟩ := z
  obtain ⟨u,v⟩ := meet k
  have e := u.symm.trans v
  have p := distinct (show idx k<idx k+2 by omega)
  have q := distinct (show idx k<idx k+4 by omega)
  have s := distinct (show idx k+2<idx k+4 by omega)
  have g : 32≤idx k := by unfold idx;omega
  rcases (show i≤j ∧ i≤l ∨ j≤i ∧ j≤l ∨ l≤i ∧ l≤j by omega) with ⟨f,h⟩|⟨f,h⟩|⟨f,h⟩
  · exact ordered g b c d f h p q s u v
  · exact ordered (by omega) c b d f h (Ne.symm p) s q u.symm e
  · exact ordered (by omega) d b c f h (Ne.symm q) (Ne.symm s) p v.symm e.symm
#print axioms meet
#print axioms impossible
end SummitTripleLocal

namespace SummitTripleLocal
open CrossScale Clock24 GuardSummit GuardSwitch GuardSparse GateTest FloorRoot StableEntry

theorem equal {a b n m : Nat} (x : Family a n) (y : Family b m)
    (h : run (peak n) 16=run (peak m) 16) (p : Guard a a) (q : Guard b b) : a=b := by
  obtain ⟨_,u,_,_,_,_,⟨i,r⟩,_⟩ := x
  obtain ⟨_,v,_,_,_,_,⟨j,s⟩,_⟩ := y
  have w : run a (i+16)=run b (j+16) := by rw [shifted,shifted b,r,s];exact h
  exact Nat.le_antisymm (p _ _ _ v w.symm) (q _ _ _ u w)

theorem fail (k : Nat) :
    ∃ a n, (n=idx k ∨ n=idx k+2 ∨ n=idx k+4) ∧ Family a n ∧ ¬Guard a a := by
  have o : idx k%2=1 := by unfold idx;omega
  have g : 32≤idx k := by unfold idx;omega
  obtain ⟨a,x⟩ := summit o (by omega)
  obtain ⟨b,y⟩ := summit (n:=idx k+2) (by omega) (by omega)
  obtain ⟨c,z⟩ := summit (n:=idx k+4) (by omega) (by omega)
  by_cases h : Guard a a
  · by_cases l : Guard b b
    · by_cases t : Guard c c
      · have f := equal x y (meet k).1 h l
        have e := equal x z (meet k).2 h t
        subst b;subst c
        exact False.elim (impossible (a:=a) k x.2.2.2.2.2.2.1 y.2.2.2.2.2.2.1 z.2.2.2.2.2.2.1)
      · exact ⟨c,_,.inr (.inr rfl),z,t⟩
    · exact ⟨b,_,.inr (.inl rfl),y,l⟩
  · exact ⟨a,_,.inl rfl,x,h⟩

theorem unbounded (B : Nat) : ∃ a>B, Candidates a ∧ ∃ n, Family a n ∧
    a.log2<n ∧ ∃ d>n, ¬Check a d := by
  have cap (a : Nat) : ∃ N, ∀ n, Family a n ∧ ¬Guard a a → n≤N := by
    by_cases g : Guard a a
    · exact ⟨0,fun _ h => False.elim (h.2 g)⟩
    obtain ⟨d,p⟩ := @Classical.byContradiction (∃ d, ¬Check a d)
      (fun no => g (pass.mpr (fun d => Classical.byContradiction (fun f => no ⟨d,f⟩))))
    exact ⟨d,fun n h => Nat.le_of_not_gt fun l => p (finite h.1.2.2.2.2.2.1 d (by omega))⟩
  obtain ⟨L,h⟩ := PairTrace.bound (fun a n => Family a n ∧ ¬Guard a a) cap B
  obtain ⟨a,n,l,f,u⟩ := fail L
  have big : L<n := by unfold idx at l;omega
  obtain ⟨d,p⟩ := @Classical.byContradiction (∃ d, ¬Check a d)
    (fun no => u (pass.mpr (fun d => Classical.byContradiction (fun v => no ⟨d,v⟩))))
  exact ⟨a,Nat.lt_of_not_ge fun b => Nat.not_le_of_gt big (h _ b n ⟨f,u⟩),
    ⟨f.2.2.2.1,f.2.2.2.2.1⟩,n,f,(Nat.log2_lt (by have := f.1;omega)).mpr f.2.2.1,
    d,Nat.lt_of_not_ge fun v => p (finite f.2.2.2.2.2.1 d v),p⟩
#print axioms fail
#print axioms unbounded
end SummitTripleLocal
