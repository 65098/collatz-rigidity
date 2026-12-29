import Proofs.ClassMass
import Proofs.Competition
import MultiCover

namespace WordClasses
open WordCover OddCharge TripleAverage
open Classical

def certified (b B H d x : Nat) := Covered (fun y => b≤y ∧ y<b+B) H d x
noncomputable def part (P : Nat → Prop) (w : Nat → Nat) (x : Nat) := bit (P x) * w x
def weight (b B : Nat) (w : Nat → Nat) := bill (fun i => w (b+i)) B

theorem splitWeight (b B : Nat) (w : Nat → Nat) (P Q : Nat → Prop)
    (h : ∀ x, b≤x → x<b+B → P x → Q x) :
    weight b B (part (fun x => ¬ P x) w) =
    weight b B (part (fun x => ¬ Q x) w) +
    weight b B (part (fun x => Q x ∧ ¬ P x) w) := by
  unfold weight
  rw [← TripleAverage.add]
  apply Competition.sumEq
  intro i hi
  by_cases p : P (b+i)
  · simp [part,bit,p,h _ (by omega) (by omega) p]
  · by_cases q : Q (b+i) <;> simp [part,bit,p,q]

theorem remaining (b B H d t : Nat) (w : Nat → Nat) (h : d≤t) :
    weight b B (part (fun x => ¬certified b B H d x) w) =
    weight b B (part (fun x => ¬certified b B H t x) w) +
    total (keys t b B) (fun k => bit (marked t b B H k) *
      mass t b B (part (fun x => ¬certified b B H d x) w) k) := by
  rw [coverageMass,splitWeight b B w (certified b B H d) (certified b B H t)
    (fun _ _ _ p => WordCover.mono p h)]
  apply congrArg (Nat.add _)
  unfold weight
  apply Competition.sumEq
  intro i _
  unfold certified
  by_cases p : Covered (fun y => b≤y ∧ y<b+B) H t (b+i) <;> by_cases r : Covered (fun y => b≤y ∧ y<b+B) H d (b+i) <;> simp [part,bit,p,r]

theorem remDrop (N d t b B : Nat) (h : d≤t) :
    MultiCover.rem N d b B = MultiCover.rem N t b B +
    total (keys t b B) (fun k => bit (marked t b B (2*N) k) *
      mass t b B (fun x => bit (¬certified b B (2*N) d x)) k) := by
  have unit (P : Nat → Prop) : part P (fun _ => 1) = fun x => bit (P x) := by funext x; simp [part]
  simpa only [weight,unit,Nat.mul_one,MultiCover.rem,certified] using
    remaining b B (2*N) d t (fun _ => 1) h

theorem partMass (d b B : Nat) (w : Nat → Nat) (P : Nat → Prop) (k : Key) :
    mass d b B w k = mass d b B (part P w) k +
      mass d b B (part (fun x => ¬P x) w) k := by
  unfold mass
  rw [← TripleAverage.add]
  apply Competition.sumEq
  intro i _
  by_cases p : P (b+i) <;> simp [part,bit,p]

def cross (d b B : Nat) (u v : Nat → Nat) :=
  total (keys d b B) (fun k => 2*(mass d b B u k * mass d b B v k))

theorem energySplit (d b B : Nat) (w : Nat → Nat) (P : Nat → Prop) :
    energy d b B w = energy d b B (part P w) +
      energy d b B (part (fun x => ¬P x) w) +
      cross d b B (part P w) (part (fun x => ¬P x) w) := by
  unfold energy cross
  rw [← totalAdd,← totalAdd]
  apply congrArg (total _)
  funext k
  rw [partMass d b B w P]
  generalize mass d b B (part P w) k = a
  generalize mass d b B (part (fun x => ¬P x) w) k = c
  simp only [Nat.pow_two,Nat.add_mul,Nat.mul_add]
  rw [Nat.mul_comm c a]
  omega

theorem noCross (d b B H : Nat) (w : Nat → Nat) :
    cross d b B (part (certified b B H d) w)
      (part (fun x => ¬certified b B H d x) w) = 0 := by
  unfold cross
  generalize keys d b B = l
  induction l with
  | nil => rfl
  | cons k l ih =>
    rw [total,ih,Nat.add_zero]
    have z (P : Nat → Prop) (a : ∀ x, key d x=k → ¬P x) :
        mass d b B (part P w) k = 0 := by
      unfold mass
      clear ih
      induction B with
      | zero => rfl
      | succ n g =>
        rw [bill,g]
        by_cases e : key d (b+n)=k
        · simp [e,part,bit,a _ e]
        · simp [e]
    by_cases p : marked d b B H k
    · rw [z (fun x => ¬certified b B H d x) (by
        intro x e; simp [certified,covered,e,p]),Nat.mul_zero,Nat.mul_zero]
    · rw [z (certified b B H d) (by
        intro x e; simp [certified,covered,e,p]),Nat.zero_mul,Nat.mul_zero]

theorem mergeGain (d t b B H : Nat) (w : Nat → Nat) (h : d≤t) :
    let u := part (certified b B H d) w
    let v := part (fun x => ¬certified b B H d x) w
    let R := fun x y => EqWord t x y ∧ ¬EqWord d x y
    energy t b B w = energy d b B w + pairs b B u R + pairs b B v R + cross t b B u v := by
  dsimp only
  rw [energySplit t b B w (certified b B H d),energySplit d b B w (certified b B H d),
    noCross,gain d t b B _ h,gain d t b B _ h]
  omega

end WordClasses
