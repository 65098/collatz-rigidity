-- Lean 4.30.0-rc2. Two actual shared columns force a clock identity or a large odd discrepancy.
import GuardLinkRigid
namespace GuardLinkClock
open GuardLinkScale GuardDualTable GuardDualStrip GuardDualOrder GuardDualSlope GuardDualShift
open ForestLateTable Finset Classical StripTriStamp
noncomputable section
variable {n : ℕ} {S U : Finset ℕ} {F G : ℕ → Data n}
def time (X : Data n) (j : Col n) (b : Bool) := if b then X.t j else X.m j
def odd (X : Data n) (j : Col n) (b : Bool) := if b then p X j else o X j
theorem err (f : Ordered S F) {i k} (u : i∈S) (v : k∈S) (e : low (F i)<low (F k))
    (j : Col n) (b : Bool) :
    let d := sep (F i) (F k) j b
    let a := 3^odd (F k) j b*(low (F k)-low (F i))
    (d-1)*2^time (F k) j b≤a ∧ a≤(d+1)*2^time (F k) j b := by
  obtain ⟨x,y⟩ := representation f.1 u v j
  obtain ⟨z,t⟩ := representation f.1 v v j
  cases b
  · simp only [sep,out,time,odd,Bool.false_eq_true,↓reduceIte,x,z,Z]
    exact ForestCoreGap.error e.le
  simp only [sep,out,time,odd,↓reduceIte,y,t,GuardDualOrder.V,add_assoc]
  exact ForestCoreGap.error (u:=GuardDualStrip.add (F k) j+1) (r:=R (F k) j) e.le
theorem rel (f : Ordered S F) {i k} (u : i∈S) (v : k∈S) (e : low (F i)<low (F k))
    (j l : Col n) (b c : Bool) :
    3^odd (F k) l c*2^time (F k) j b*(sep (F i) (F k) j b-1) ≤
      3^odd (F k) j b*2^time (F k) l c*(sep (F i) (F k) l c+1) := by
  linarith only [Nat.mul_le_mul_left (3^odd (F k) l c) (err f u v e j b).1,
    Nat.mul_le_mul_left (3^odd (F k) j b) (err f u v e l c).2]
theorem spacing (f : Kept S F) {i k} (u : i∈S) (v : k∈S) (e : low (F i)<low (F k))
    (j : Col n) (b : Bool) : radix n≤sep (F i) (F k) j b := by
  have h := f.2.2.1 i u k v j
  have g : out (F i) j b%radix n=out (F k) j b%radix n := by
    cases b
    · exact congrArg (fun t => t.2.2.1) h
    exact congrArg (fun t => t.2.2.2) h
  have w := (GuardLinkScale.mono f.1.1 u v j b).mp e
  exact Nat.le_of_dvd (Nat.sub_pos_of_lt w) ((Nat.modEq_iff_dvd' w.le).mp g)

def sum (fn : Data n → Col n → Bool → ℕ) (X Y : Data n) (A B : Anchor n) :=
  fn X B.r B.side+fn Y A.s A.side
def delta (X Y : Data n) (A B : Anchor n) :=
  (sum odd X Y A B-sum odd X Y B A)+(sum odd X Y B A-sum odd X Y A B)
def Equal (X Y : Data n) (A B : Anchor n) :=
  sum odd X Y A B=sum odd X Y B A ∧ sum time X Y A B=sum time X Y B A

theorem rigid (f : Kept S F) (g : Kept U G) {A B : Anchor n} {i k}
    (u : i∈GuardLinkScale.join S U F G A) (v : k∈GuardLinkScale.join S U F G A)
    (e : low (F i.1)<low (F k.1))
    (r : out (F i.1) B.r B.side=out (G i.2) B.s B.side)
    (s : out (F k.1) B.r B.side=out (G k.2) B.s B.side)
    (d : 8*3^delta (F k.1) (G k.2) A B+1<min (sep (F i.1) (F k.1) A.r A.side)
        (sep (F i.1) (F k.1) B.r B.side)) : Equal (F k.1) (G k.2) A B := by
  obtain ⟨a,b,h⟩ := GuardLinkScale.mem u
  obtain ⟨x,y,t⟩ := GuardLinkScale.mem v
  have z := (align f.1.1 g.1.1 u v).mp e
  have eqA : sep (G i.2) (G k.2) A.s A.side=sep (F i.1) (F k.1) A.r A.side := by
    rw [sep,sep,h,t]
  have eqB : sep (G i.2) (G k.2) B.s B.side=sep (F i.1) (F k.1) B.r B.side := by
    rw [sep,sep,r,s]
  have p := rel g.1.1 b y z B.s A.s B.side A.side
  have q := rel g.1.1 b y z A.s B.s A.side B.side
  rw [eqA,eqB] at p q
  have res : sum odd (F k.1) (G k.2) A B=sum odd (F k.1) (G k.2) B A ∧
        sum time (F k.1) (G k.2) B A=sum time (F k.1) (G k.2) A B := by
      apply GuardLinkRigid.rigid (lt_min_iff.mp d).1 (lt_min_iff.mp d).2
      · unfold sum
        rw [pow_add,pow_add,pow_add,pow_add]
        linarith only [Nat.mul_le_mul (rel f.1.1 a x e A.r B.r A.side B.side) p]
      unfold sum
      rw [pow_add,pow_add,pow_add,pow_add]
      linarith only [Nat.mul_le_mul (rel f.1.1 a x e B.r A.r B.side A.side) q]
  exact ⟨res.1,res.2.symm⟩
#print axioms rigid
end
end GuardLinkClock
