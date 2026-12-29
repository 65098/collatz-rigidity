-- Lean 4.30.0-rc2. Count centres, not pairs or possible anchor differences.
import StripLooseProduct
namespace StripFuzzySpan
open GuardLinkScale GuardDualTable GuardDualSlope GuardDualHalf GuardDualFuture ForestGateFamily
open ForestLateScale StripLoose GuardPackShape Finset Classical
noncomputable section
variable {n : ℕ} {S : Finset ℕ} {F G : ℕ → Data n} {i k : ℕ}
theorem shrinkPair (a : 2^128≤n) (g : Base S F) (u : i∈S) (v : k∈S)
    (r : Col n) (b : Bool) (e : stride n≤sep (F i) (F k) r b) :
    Shrink (F i) (F k) := by
  have p : 0<stride n := Nat.two_pow_pos _
  have l : GuardDualStrip.low (F i)<GuardDualStrip.low (F k) := by
    by_contra! t
    have := monotone g v u t r b
    unfold sep at e;omega
  let T : Finset ℕ := {i,k}
  have s : T⊆S := by
    intro z t
    simp only [T,mem_insert,mem_singleton] at t
    rcases t with rfl|rfl <;> assumption
  have h : Base T F := ⟨⟨fun x w => g.1.1 x (s w),fun x w y z => g.1.2 x (s w) y (s z)⟩,
    fun x w y z => g.2 x (s w) y (s z)⟩
  have q : Loose T F := by
    apply loose a h r b
    intro x w y z ne
    simp only [T,mem_insert,mem_singleton] at w z
    unfold sep at e
    rcases w with rfl|rfl <;> rcases z with rfl|rfl <;> omega
  exact q.2.2 i (by simp [T]) k (by simp [T]) l

theorem move {A : Anchor n} {j l : Col n} (sf : Shrink (F i) (F k)) (sg : Shrink (G i) (G k))
    (e : sep (F i) (F k) A.r A.side ≤ 2*sep (G i) (G k) A.s A.side)
    (p : Offset A j l 14 (F k) (G k)) :
    14 * sep (F i) (F k) j false ≤ sep (G i) (G k) l true := by
  have P := (sf j A.r false A.side).2
  have Q := (sg A.s l A.side true).2
  have h : 2^14*sep (F i) (F k) j false≤1152*sep (G i) (G k) l true := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos ((F k).h A.r+(G k).h l))
    rw [← mul_assoc,← pow_add]
    apply (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<2) p)).trans
    rw [pow_add,pow_add]
    linarith only [Nat.mul_le_mul_left (2^(G k).h A.s) P,Nat.mul_le_mul_left (2^(F k).h A.r) Q,
      Nat.mul_le_mul_left (2^(G k).h A.s*2^(F k).h A.r) e]
  omega

theorem small {x y c b R : ℕ} (p : 0<b) (l : c≤8*b) (g : 14*x≤y)
    (e : b*y≤c*x+48*b*R) : y≤112*R := by
  apply Nat.le_of_mul_le_mul_left _ p
  linarith only [Nat.mul_le_mul_right x l,Nat.mul_le_mul_left b g,e]
def Around (x y R : ℕ) := x≤y+R ∧ y≤x+R
def hit (x : ℕ) (X Y : Data n) (A : Anchor n) (j l : Col n) (R : ℕ) :=
  Around x (out X A.r A.side) R ∧ Around x (out Y A.s A.side) R ∧ Offset A j l 14 X Y
def band (X Y : Data n) (j l : Col n) (c b R : ℕ) :=
  c*X.z j≤b*Y.v l+24*b*R ∧ b*Y.v l≤c*X.z j+24*b*R
def span (n R : ℕ) := 2^(width n+12)*R

theorem distance (a : 2^128≤n) (f : Base S F) (g : Base S G) (u : i∈S) (v : k∈S)
    {A : Anchor n} {j l : Col n} {R c b : ℕ} (pos : 0<R) (p : 0<b) (z : c≤8*b)
    (x : hit i (F i) (G i) A j l R) (y : hit k (F k) (G k) A j l R)
    (m : band (F i) (G i) j l c b R) (w : band (F k) (G k) j l c b R) :
    k < i+span n R := by
  by_contra! t
  have S1 : 32 ≤ stride n := by unfold stride;rw [pow_add];have := Nat.two_pow_pos (width n);omega
  have S2 : span n R=stride n*R*128 := by
    rw [span,stride,pow_add,pow_add];ring
  have S3 := Nat.mul_le_mul_right R S1
  have S4 := Nat.le_mul_of_pos_right (stride n) pos
  obtain ⟨⟨x1,x2⟩,⟨x3,x4⟩,_⟩ := x
  obtain ⟨⟨y1,y2⟩,⟨y3,y4⟩,d⟩ := y
  have sf := shrinkPair a f u v A.r A.side (by unfold sep;omega)
  have sg := shrinkPair a g u v A.s A.side (by unfold sep;omega)
  have q := move sf sg (by unfold sep;omega : sep (F i) (F k) A.r A.side ≤ 2*sep (G i) (G k) A.s A.side) d
  have lh := (sf j j false false).1
  have rh := (sg l l true true).1
  simp only [sep,out,Bool.false_eq_true,↓reduceIte] at q lh rh
  have vv : (G k).v l-(G i).v l≤112*R := by
    apply small p z q
    linarith only [m.1,w.2,congrArg (c * ·) (Nat.add_sub_of_le (by omega : (F i).z j≤(F k).z j)),
      congrArg (b * ·) (Nat.add_sub_of_le (by omega : (G i).v l≤(G k).v l))]
  have hg := ((g.1.1 k v).2 l).1.2
  have ha := ((g.1.1 k v).2 A.s).1.1
  have e : 2^(G k).h l ≤ 2^(G k).h A.s*2^width n := by
    rw [← pow_add];exact Nat.pow_le_pow_right (by decide) (by unfold width base;omega)
  have low : sep (G i) (G k) A.s A.side≤24*2^width n*(112*R) := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos ((G k).h A.s))
    apply (sg A.s l A.side true).2.trans
    have s : sep (G i) (G k) l true≤112*R := vv
    exact (Nat.mul_le_mul_left 24 (Nat.mul_le_mul e s)).trans_eq (by ring)
  have r : 24*2^width n*(112*R)=84*(stride n*R) := by rw [stride,pow_add];ring
  unfold sep at low;omega

#print axioms distance
end
end StripFuzzySpan
