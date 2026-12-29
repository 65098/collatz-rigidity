-- Lean 4.19 / 4.30-rc2, depends on IslandNine and its imports.
import IslandNine
namespace IslandTenLift
open OrbitBirth IslandRules CrossScale Clock24 GateTest WordCover AdjacentSmall

def Row (k y : Nat) : Prop :=
  y=2048*k+240 ∨ y=3072*k+360 ∨ y=6144*k+720 ∨ y=12288*k+1440

theorem unique {k l y : Nat} (p : Row k y) (q : Row l y) : k=l := by
  unfold Row at *
  rcases p with h|h|h|h <;> rcases q with g|g|g|g <;> omega

private theorem rule (x k a b : Nat) (no : ¬∃ y, Row k y ∧ Island y)
    (ok : (a,b)∈[(2048,240),(3072,360),(6144,720),(12288,1440)]) :
    ink x k (2*a) (2*b+1)=ink x k a b ∨ ink x k (2*a) (2*b+1)=ink x k a (b+1) := by
  have row : Row k (a*k+b) := by
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at ok
    rcases ok with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [Row]
  unfold ink
  rw [Nat.mul_assoc,← Nat.add_assoc (2*(a*k)),← Nat.mul_add,← Nat.add_assoc (a*k)]
  by_cases p : Converges (2*(a*k+b)+1) ↔ Converges (a*k+b)
  · exact .inl ((same _ _ _).mpr p)
  right
  apply (same _ _ _).mpr
  apply Classical.byContradiction
  intro q
  have e : Converges (a*k+b) ↔ Converges (a*k+b+1) := by
    by_cases z : Converges (2*(a*k+b)+1) <;> simp [z] at p q <;> simp [p,q]
  exact no ⟨_,row,e,fun g => p g.symm⟩

theorem project (k : Nat) (d : diff (162*k+19)) : ∃ y, Row k y ∧ Island y := by
  apply Classical.byContradiction
  intro no
  let x := 256*k+29
  have h : Island (256*k+29) := ((IslandNine.equiv k).mpr d).1
  have l : ink x k 256 29=0 := by simp [ink,col,x]
  have r : ink x k 256 30=0 := by
    unfold ink
    rw [show 256*k+30=x+1 by unfold x;omega]
    simp [col,show Converges (x+1) ↔ Converges x from h.1.symm]
  have m : ink x k 512 59=1 := by
    unfold ink
    rw [show 512*k+59=2*x+1 by unfold x;omega]
    simp [col,show ¬(Converges (2*x+1) ↔ Converges x) from fun e => h.2 e.symm]
  have s1 : ink x k 768 89=1 := (odd x k 256 29).symm.trans m
  have s2 : ink x k 1152 134=1 := (odd x k 384 44).symm.trans s1
  have s3 : ink x k 576 67=1 := (even x k 576 67).symm.trans s2
  have s4 : ink x k 864 101=1 := (odd x k 288 33).symm.trans s3
  have s5 : ink x k 1296 152=1 := (odd x k 432 50).symm.trans s4
  have s6 : ink x k 2592 304=1 := (even x k 1296 152).trans s5
  have s7 : ink x k 5184 608=1 := (even x k 2592 304).trans s6
  have s8 : ink x k 10368 1216=1 := (even x k 5184 608).trans s7
  have s9 : ink x k 20736 2432=1 := (even x k 10368 1216).trans s8
  have s10 : ink x k 13824 1621=1 := (odd x k 6912 810).trans s9
  have s11 : ink x k 27648 3242=1 := (even x k 13824 1621).trans s10
  have s12 : ink x k 18432 2161=1 := (odd x k 9216 1080).trans s11
  have s13 : ink x k 36864 4322=1 := (even x k 18432 2161).trans s12
  have s14 : ink x k 24576 2881=1 := (odd x k 12288 1440).trans s13
  have s16 : ink x k 384 44=0 := (odd x k 128 14).symm.trans l
  have s17 : ink x k 192 22=0 := (even x k 192 22).symm.trans s16
  have s18 : ink x k 96 11=0 := (even x k 96 11).symm.trans s17
  have s19 : ink x k 144 17=0 := (odd x k 48 5).symm.trans s18
  have s20 : ink x k 288 34=0 := (even x k 144 17).trans s19
  have s21 : ink x k 576 68=0 := (even x k 288 34).trans s20
  have s22 : ink x k 384 45=0 := (odd x k 192 22).trans s21
  have s23 : ink x k 768 90=0 := (even x k 384 45).trans s22
  have s24 : ink x k 1536 180=0 := (even x k 768 90).trans s23
  have s25 : ink x k 3072 360=0 := (even x k 1536 180).trans s24
  have s26 : ink x k 6144 720=0 := (even x k 3072 360).trans s25
  have s27 : ink x k 12288 1440=0 := (even x k 6144 720).trans s26
  have s28 : ink x k 12288 1441=1 := IslandRules.right (rule x k 12288 1440 no (by decide)) s14 s27 (by decide)
  have s30 : ink x k 512 60=0 := (even x k 256 30).trans r
  have s31 : ink x k 1024 120=0 := (even x k 512 60).trans s30
  have s32 : ink x k 2048 240=0 := (even x k 1024 120).trans s31
  have s33 : ink x k 1152 136=0 := (even x k 576 68).trans s21
  have s34 : ink x k 2304 272=0 := (even x k 1152 136).trans s33
  have s35 : ink x k 1536 181=0 := (odd x k 768 90).trans s34
  have s36 : ink x k 3072 362=0 := (even x k 1536 181).trans s35
  have s37 : ink x k 2048 241=0 := (odd x k 1024 120).trans s36
  have s38 : ink x k 4096 481=0 := IslandRules.mid (rule x k 2048 240 no (by decide)) s32 s37
  have s39 : ink x k 6144 722=0 := (odd x k 2048 240).symm.trans s38
  have s40 : ink x k 3072 361=0 := (even x k 3072 361).symm.trans s39
  have s41 : ink x k 6144 721=0 := IslandRules.mid (rule x k 3072 360 no (by decide)) s25 s40
  have s42 : ink x k 12288 1441=0 := IslandRules.mid (rule x k 6144 720 no (by decide)) s26 s41
  exact (by decide : 1≠0) (s28.symm.trans s42)

def slope (x i : Nat) := 3^odds x i * 2^(10-i)
theorem line (x i t : Nat) (h : i≤10) :
    run (x+1024*t) i = run x i + slope x i*t := by
  have u : 1024*t=2^i*(2^(10-i)*t) := by
    rw [← Nat.mul_assoc,← Nat.pow_add,Nat.add_sub_of_le h]
  rw [u,(DeepFork.shadow x _ i).2,slope,Nat.mul_assoc]

def check (r i j : Nat) : Bool :=
  let a := slope (2*r) i
  let b := slope (2*r+2) j
  let p := run (2*r) i
  let q := run (2*r+2) j
  decide ((a≤b ∧ p<q) ∨ (b≤a ∧ q<p))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem table : ([240,360,720,1440].all fun r =>
    (List.range 11).all fun i => (List.range 11).all fun j => check r i j)=true := by
  decide +kernel

def Apart (y : Nat) := ∀ i j : Nat, i≤10 → j≤10 → run (2*y) i ≠ run (2*y+2) j

theorem apart {k y : Nat} (p : Row k y) : Apart y := by
  obtain ⟨r,w,t,e⟩ : ∃ r∈[240,360,720,1440], ∃ t : Nat, y=r+512*t := by
    rcases p with h|h|h|h
    · exact ⟨240,by decide,4*k,by omega⟩
    · exact ⟨360,by decide,6*k,by omega⟩
    · exact ⟨720,by decide,12*k,by omega⟩
    · exact ⟨1440,by decide,24*k,by omega⟩
  intro i j a b
  have u := List.all_eq_true.mp (List.all_eq_true.mp table r w) i (List.mem_range.mpr (by omega))
  have v := List.all_eq_true.mp u j (List.mem_range.mpr (by omega))
  change check r i j=true at v
  simp only [check,decide_eq_true_eq] at v
  rw [show 2*y+2=2*r+2+1024*t by omega,show 2*y=2*r+1024*t by omega,line _ _ _ a,line _ _ _ b]
  rcases v with h|h <;> have := Nat.mul_le_mul_right t h.1 <;> omega

theorem transfer (n : Nat) (h : ∃ k, n=162*k+19 ∧ diff n) :
    ∃ y, 12*n≤y ∧ y<76*n ∧ Clean y ∧ Apart y ∧
      ∀ l, Row l y → n=162*l+19 := by
  obtain ⟨k,rfl,d⟩ := h
  obtain ⟨y,p,q⟩ := project k d
  refine ⟨y,?_,?_,⟨q,?_,?_⟩,apart p,fun l g => by rw [unique p g]⟩ <;>
    rcases p with u|u|u|u <;> omega
#print axioms project
#print axioms transfer
end IslandTenLift

namespace IslandTenLift
open OrbitBirth IslandRules PrimitiveRoots FloorUnion Classical
theorem count (N : Nat) :
    tally (fun x => N≤x ∧ x%256=29 ∧ Island x) (2*N) ≤
    tally (fun y => 8*N≤y ∧ Clean y ∧ Apart y) (100*N) := by
  rw [← Nat.one_mul (tally (fun y => 8*N≤y ∧ Clean y ∧ Apart y) _)]
  apply sumCover _ _ (fun y x => Row (x/256) y ∧ x%256=29)
  · rintro x l ⟨a,b,c⟩
    have e : IslandNine.x (x/256)=x := by unfold IslandNine.x;omega
    have d : Clean (IslandNine.x (x/256)) := by rw [e]; exact ⟨c,by omega,by omega⟩
    obtain ⟨y,p,q⟩ := project _ ((IslandNine.equiv _).mp d)
    refine ⟨y,?_,⟨?_,⟨q,?_,?_⟩,apart p⟩,p,b⟩ <;>
      rcases p with u|u|u|u <;> omega
  intro y _ _
  apply cover _ (fun _ x => Row (x/256) y ∧ x%256=29)
  · exact fun x _ h => ⟨0,by decide,h⟩
  rintro j _ x _ z _ ⟨p,a⟩ ⟨q,b⟩
  have := unique p q
  omega
#print axioms count
end IslandTenLift
