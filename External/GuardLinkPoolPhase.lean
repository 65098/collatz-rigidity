-- Lean 4.30.0-rc2. Exact projected differences from a single anchor. No fixed left pivot.
import IslandPortRatioPoolJoint
namespace GuardLinkPoolPhase
open ForestPoolPairs GuardLinkFan GuardDualTable GuardDualSlope GuardDualStrip
open IslandPortRatioPoolMatch IslandPortRatioPoolWord IslandPortRatioPalette
open IslandPortRatioRelay StripTriStamp Finset Classical
noncomputable section
variable {n : ℕ} {P Q : Pair n} {E V : Finset ℕ}
def baseX (P : Pair n) (x : ℕ) := GuardDualStrip.low (atRow P x)
def a (P : Pair n) (j : Col n) (b : Bool) := mult (rowPort P) j b
def m (P : Pair n) (j : Col n) (b : Bool) := den (rowPort P) j b
def flag (P : Pair n) (j : Col n) (b : Bool) := add (row P) j + if b then 1 else 0
def offset (P : Pair n) (j : Col n) (b : Bool) := if b then R (row P) j else L (row P) j
def rem0 (P : Pair n) (j : Col n) (b : Bool) (x : ℕ) :=
  a P j b*(baseX P x+flag P j b)%m P j b
def value (P : Pair n) (j : Col n) (b : Bool) (x : ℕ) := out (atRow P x) j b
def disp (P : Pair n) (j : Col n) (b : Bool) (x y : ℕ) :=
  (a P j b:ℤ)*((baseX P x:ℤ)-baseX P y)
theorem pos (P : Pair n) (j : Col n) (b : Bool) : 0<m P j b := by
  unfold m den;split <;> positivity
theorem formula (p : real P) {x} (s : x∈rows P) (j) (b) :
    value P j b x=a P j b*(baseX P x+flag P j b)/m P j b+offset P j b := by
  have g := p.1.2.2.2.2.2.2.1 P.v p.2.2
  have r := GuardDualOrder.representation g.1.1.1.1.1.1.1 (mem_erase.mp s).2 g.2.1 j
  cases b
  · simpa only [value,out,a,m,mult,den,baseX,atRow,rowPort,flag,offset,row,GuardDualOrder.Z,
      Bool.false_eq_true,↓reduceIte,add_zero] using r.1
  simpa only [value,out,a,m,mult,den,baseX,atRow,rowPort,flag,offset,row,GuardDualOrder.V,
    ↓reduceIte,add_assoc] using r.2
theorem identity (p : real P) {x y} (s : x∈rows P) (t : y∈rows P) (j) (b) :
    disp P j b x y=(m P j b:ℤ)*((value P j b x:ℤ)-value P j b y)+
      ((rem0 P j b x:ℤ)-rem0 P j b y) := by
  have h (i) := Nat.mod_add_div (a P j b*(baseX P i+flag P j b)) (m P j b)
  have X := h x
  have Y := h y
  zify at X Y
  rw [formula p s,formula p t]
  unfold disp rem0
  push_cast
  linarith only [X,Y]
theorem anchor (p : real P) (j) (b) {i : ℕ → ℕ} (u : E.Nonempty) (g : ∀ y∈E, i y∈rows P) :
    ∃ o∈E, ∀ y∈E, disp P j b (i y) (i o)/(m P j b:ℤ)=
      (value P j b (i y):ℤ)-value P j b (i o) := by
  obtain ⟨o,v,t⟩ := exists_min_image E (fun y => rem0 P j b (i y)) u
  refine ⟨o,v,?_⟩
  intro y r
  have h := t y r
  have c : rem0 P j b (i y)<m P j b := Nat.mod_lt _ (pos P j b)
  rw [identity p (g y r) (g o v),add_comm,Int.add_mul_ediv_left _ _ (by exact_mod_cast (pos P j b).ne'),
    Int.ediv_eq_zero_of_lt (by omega) (by omega),zero_add]
#print axioms anchor
end
end GuardLinkPoolPhase
