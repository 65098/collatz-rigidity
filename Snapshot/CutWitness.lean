import Std

/- A path is made of ordinary Collatz edges (cost one) and allowed
   auxiliary pairs (cost zero). Both may be traversed in either direction. -/
namespace CutWitness

def C (x : Nat) : Nat := if x % 2 = 0 then x/2 else 3*x+1

inductive Visits (v : Nat) : Nat → Prop
  | now : Visits v v
  | before {x : Nat} : Visits v (C x) → Visits v x

theorem sameAway {x v : Nat} (h : x ≠ v) :
    Visits v x ↔ Visits v (C x) := by
  constructor
  · intro p
    cases p with
    | now => exact False.elim (h rfl)
    | before t => exact t
  · exact Visits.before

inductive Path (useEdge allow : Nat → Prop) : Nat → Nat → Nat → Prop
  | stay (x : Nat) : Path useEdge allow x x 0
  | ordinary (x : Nat) : useEdge x → Path useEdge allow x (C x) 1
  | aux (j : Nat) : allow j → Path useEdge allow (6*j+1) (6*j+2) 0
  | rev {x y a : Nat} : Path useEdge allow x y a → Path useEdge allow y x a
  | join {x y z a b : Nat} : Path useEdge allow x y a → Path useEdge allow y z b →
      Path useEdge allow x z (a+b)

def size (x : Nat) := if x % 6 = 2 then x+1 else x+2
def coef (x : Nat) := if x % 6 = 4 then 2 else 3
def W (x : Nat) := coef x * (size x * size x)

theorem freePair (j : Nat) :
    W (6*j+1) = 3*((6*j+3)*(6*j+3)) ∧ W (6*j+2) = W (6*j+1) := by
  have h1 : (6*j+1)%6 = 1 := by omega
  have h2 : (6*j+2)%6 = 2 := by omega
  simp [W, coef, size, h1, h2, Nat.add_assoc]

theorem square {a b : Nat} (k : Nat) (h : a ≤ k*b) :
    a*a ≤ (k*k)*(b*b) := by
  calc
    _ ≤ (k*b)*(k*b) := Nat.mul_le_mul h h
    _ = _ := by ac_rfl

theorem ratioTwo {x y : Nat} (h : size x ≤ 2*size y) :
    W x ≤ 6*W y := by
  have h1 : coef x ≤ 3 := by unfold coef; split <;> omega
  have h2 : 2 ≤ coef y := by unfold coef; split <;> omega
  unfold W
  calc
    _ ≤ 3 * ((2*2)*(size y*size y)) := Nat.mul_le_mul h1 (square 2 h)
    _ = 6 * (2*(size y*size y)) := by simp only [← Nat.mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h2)

theorem ordinaryFactor (x : Nat) :
    W x ≤ 6*W (C x) ∧ W (C x) ≤ 6*W x := by
  constructor
  · apply ratioTwo
    unfold size C
    split <;> split <;> split <;> omega
  · by_cases even : x % 2 = 0
    · apply ratioTwo
      simp only [C, if_pos even]
      unfold size
      split <;> split <;> omega
    · have h1 : coef x = 3 := by unfold coef; split <;> omega
      have h2 : coef (C x) = 2 := by
        simp only [C, if_neg even, coef]
        split <;> omega
      have sz : size (C x) ≤ 3*size x := by
        simp only [C, if_neg even, size]
        split <;> split <;> omega
      unfold W
      rw [h1,h2]
      calc
        _ ≤ 2 * ((3*3)*(size x*size x)) := Nat.mul_le_mul_left _ (square 3 sz)
        _ = _ := by simp only [← Nat.mul_assoc]

theorem scale {a b x y z : Nat} (h : x ≤ 6^a*y) (g : y ≤ 6^b*z) :
    x ≤ 6^(a+b)*z := by
  rw [Nat.pow_add,Nat.mul_assoc]
  exact Nat.le_trans h (Nat.mul_le_mul_left _ g)

variable {useEdge allow : Nat → Prop} {x y a : Nat}

theorem needsEdge {v : Nat} (p : Path useEdge allow x y a)
    (auxSame : ∀ j, allow j → (Visits v (6*j+1) ↔ Visits v (6*j+2)))
    (diff : ¬(Visits v x ↔ Visits v y)) : useEdge v := by
  induction p with
  | stay => exact False.elim (diff Iff.rfl)
  | ordinary m hm =>
    by_cases h : m = v
    · exact h ▸ hm
    · exact False.elim (diff (sameAway h))
  | aux t ht => exact False.elim (diff (auxSame t ht))
  | rev _ ih => exact ih (fun e => diff e.symm)
  | @join m n t c d _ _ il ir =>
    by_cases same : Visits v m ↔ Visits v n
    · exact ir (fun e => diff (same.trans e))
    · exact il same

theorem growth (p : Path useEdge allow x y a) :
    W x ≤ 6^a*W y ∧ W y ≤ 6^a*W x := by
  induction p with
  | stay => simp
  | ordinary m _ => simpa using ordinaryFactor m
  | aux j _ => simp [(freePair j).2]
  | rev _ ih => exact ih.symm
  | join _ _ l r =>
    exact ⟨scale l.1 r.1, by rw [Nat.add_comm]; exact scale r.2 l.2⟩

theorem bridge {v : Nat} (p : Path useEdge allow x y a)
    (auxSame : ∀ j, allow j → (Visits v (6*j+1) ↔ Visits v (6*j+2)))
    (diff : ¬(Visits v x ↔ Visits v y)) :
    ∃ i j : Nat, i+j=a ∧ W x ≤ 6^i*W v ∧ W y ≤ 6^j*W v := by
  induction p with
  | stay => exact False.elim (diff Iff.rfl)
  | aux t ht => exact False.elim (diff (auxSame t ht))
  | ordinary m _ =>
    have eq : m = v := by
      apply Classical.byContradiction
      exact fun h => diff (sameAway h)
    subst m
    exact ⟨0,1,rfl,by simp,by simpa using (ordinaryFactor v).2⟩
  | rev _ ih =>
    obtain ⟨i,j,h,hi,hj⟩ := ih (fun e => diff e.symm)
    exact ⟨j,i,by omega,hj,hi⟩
  | @join m n t c d left right il ir =>
    by_cases same : Visits v m ↔ Visits v n
    · obtain ⟨i,j,h,hi,hj⟩ := ir (fun e => diff (same.trans e))
      exact ⟨c+i,j,by omega,scale (growth left).1 hi,hj⟩
    · obtain ⟨i,j,h,hi,hj⟩ := il same
      exact ⟨i,d+j,by omega,hi,scale (growth right).2 hj⟩

theorem lengthBound {v n : Nat} (p : Path useEdge allow (6*n+1) (6*n+2) a)
    (auxSame : ∀ j, allow j → (Visits v (6*j+1) ↔ Visits v (6*j+2)))
    (diff : ¬(Visits v (6*n+1) ↔ Visits v (6*n+2))) :
    W (6*n+1)*W (6*n+1) ≤ 6^a*(W v*W v) := by
  obtain ⟨i,j,h,hi,hj⟩ := bridge p auxSame diff
  rw [(freePair n).2] at hj
  rw [← h, Nat.pow_add]
  calc
    _ ≤ (6^i*W v)*(6^j*W v) := Nat.mul_le_mul hi hj
    _ = _ := by ac_rfl

#print axioms ordinaryFactor
#print axioms needsEdge
#print axioms bridge
#print axioms lengthBound

end CutWitness

