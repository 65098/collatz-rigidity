-- Lean 4.30.0-rc2. Absolute list of ALL shared outputs for which some two Ok rows violate separation.
import StripLoosePair
namespace StripLooseConflict
open GuardLinkScale GuardDualTable GuardDualSlope GuardDualFuture ForestGateFamily
open ForestLateScale StripLoose StripLoosePair Finset Classical
noncomputable section
variable {n : ℕ} {S : Finset ℕ}
def Hit (x : ℕ) (X Y : Data n) (A : Anchor n) (j k : Col n) (t : Fin (last n+1)) :=
    Ok X ∧ Ok Y ∧ out X A.r A.side=x ∧ out Y A.s A.side=x ∧
    Offset A j k 14 X Y ∧ Near (2^cut n t.val) (2^t.val) (X.z j) (Y.v k)
def mark (X Y : Data n) (A : Anchor n) (j k : Col n) (t : Fin (last n+1)) : Index n :=
  ((A.side,A.r,A.s),(j,k),t,keyAt X A.r A.side,keyAt Y A.s A.side)
def exponent (n : ℕ) := fee n+charge n
theorem bound (a : 2^128≤n) (h : ∀ x∈S, Conflict n x) : S.card≤2^exponent n := by
  have pick (i) (u : i∈S) : ∃ X Y : Data n, ∃ A j k t, Hit i X Y A j k t := by
    obtain ⟨X,Y,A,j,k,t,b,c,p,q,l,d,f⟩ := h i u
    exact ⟨X,Y,A,j,k,⟨t,Nat.lt_succ_of_le l⟩,b,c,p,q,d,f⟩
  letI : Nonempty (Data n) := ⟨⟨0,0,0,0,0,0⟩⟩
  letI : Nonempty (Anchor n) := ⟨⟨0,0,false⟩⟩
  choose! F G A j k t y using pick
  let V := fun q => S.filter (fun i => mark (F i) (G i) (A i) (j i) (k i) (t i)=q)
  have small (q : Index n) : (V q).card≤2^charge n := by
    let B : Anchor n := ⟨q.1.2.1,q.1.2.2,q.1.1⟩
    have uniform (i) (u : i∈V q) :
        Hit i (F i) (G i) B q.2.1.1 q.2.1.2 q.2.2.1 ∧
        keyAt (F i) B.r B.side=q.2.2.2.1 ∧ keyAt (G i) B.s B.side=q.2.2.2.2 := by
      obtain ⟨s,e⟩ := mem_filter.mp u
      unfold B
      rw [← e]
      exact ⟨y i s,rfl,rfl⟩
    have p (i) (u : i∈V q) := (uniform i u).1
    have f : Loose (V q) F := StripLoosePair.group a B.r B.side (fun i u => (p i u).1)
      (fun i u => (p i u).2.2.1) (fun i u r v => (uniform i u).2.1.trans (uniform r v).2.1.symm)
    have g : Loose (V q) G := StripLoosePair.group a B.s B.side (fun i u => (p i u).2.1)
      (fun i u => (p i u).2.2.2.1) (fun i u r v => (uniform i u).2.2.trans (uniform r v).2.2.symm)
    exact single (A:=B) (j:=q.2.1.1) (k:=q.2.1.2) f g (Nat.le_of_lt_succ q.2.2.1.isLt)
      (fun i u => (p i u).2.2.1.trans (p i u).2.2.2.1.symm)
      (fun i u => (p i u).2.2.2.2.1) (fun i u => (p i u).2.2.2.2.2)
  have s : S⊆univ.biUnion V := fun i u => mem_biUnion.mpr
    ⟨_,mem_univ _,mem_filter.mpr ⟨u,rfl⟩⟩
  have b := (card_le_card s).trans (card_biUnion_le.trans (sum_le_card_nsmul _ _ _ (fun q _ => small q)))
  rw [card_univ,smul_eq_mul] at b
  rw [exponent,pow_add]
  exact b.trans (Nat.mul_le_mul_right _ (entries n))

def banned (n : ℕ) := (range (2^height n+1)).filter (Conflict n)
theorem card (a : 2^128≤n) : (banned n).card≤2^exponent n :=
  bound a (fun _ t => (mem_filter.mp t).2)

def Clear (F : Data n) := ∀ j b, ¬Conflict n (out F j b)
theorem cross {F X Y : Data n} (w : Clear F) (u : Ok X) (v : Ok Y)
    {i : Col n} {A : Anchor n} (e : out X A.r A.side=out F i A.side)
    (f : out Y A.s A.side=out F i A.side) {j k : Col n}
    (d : Offset A j k 14 X Y) {t : ℕ} (l : t≤last n) :
    ¬Near (2^cut n t) (2^t) (X.z j) (Y.v k) :=
  fun m => w i A.side ⟨X,Y,A,j,k,t,u,v,e,f,l,d,m⟩
#print axioms bound
#print axioms card
#print axioms cross
end
end StripLooseConflict
