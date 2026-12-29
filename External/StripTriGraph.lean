-- Lean 4.30.0-rc2. Edges come from ONE row of a large Uniform matrix.
import StripTriStamp
namespace StripTriGraph
open StripTriStamp StripGateClock StripGatePixel StripGateBridge StripBucketJoint
open GuardDualTable ForestGateFamily ForestGateUniversal Finset Classical
open GuardDualSync GuardDualShift GuardDualStrip ForestDualGate
noncomputable section
variable {n : ℕ}

def Large (S : Finset ℕ) (F : ℕ → Data n) :=
  ForestBucketGrid.Uniform S F ∧
  2^bits n < (S.card+1)*2^(3*(n+1)+(extraFee n+fee n+1))
def eligible (D : Data n) := ∃ S F i, Large S F ∧ i∈S ∧ D=F i

theorem ok {D : Data n} (s : eligible D) : Ok D := by
  obtain ⟨S,F,i,m,t,rfl⟩ := s
  exact m.1.1.1.1.1 i t

theorem fit {D : Data n} (s : eligible D) : Safe D := by
  obtain ⟨S,F,i,m,t,rfl⟩ := s
  exact m.1.2.1 i t

abbrev Code := (Tag × Tag × Tag) × ℕ
def codes (n : ℕ) : Finset Code :=
  (tags n ×ˢ (tags n ×ˢ tags n)) ×ˢ range (2^precision n)
def code (D : Data n) (j r k : Fin (n+1)) : Code := ((tag D j,tag D r,tag D k),hi D r)
theorem small {D : Data n} (a : 5000≤n) (s : Ok D) (j) :
    hi D j < 2^precision n := by
  have b := (tune a (s.2 j).1).1
  have g : precision n≤D.h j+1 := by unfold valid span at b;omega
  apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
  rw [← pow_add,Nat.add_sub_of_le g]
  exact Nat.mod_lt _ (Nat.two_pow_pos _)

theorem belongs {D : Data n} (a : 5000≤n) (s : Ok D) (j r k) : code D j r k ∈ codes n := by
  simp only [code,codes,mem_product,mem_range]
  exact ⟨⟨StripTriStamp.mem a s j,StripTriStamp.mem a s r,StripTriStamp.mem a s k⟩,small a s r⟩

theorem overlap {D : Data n} (a : 5000≤n) (s : Ok D) {j k}
    (l : D.h k<D.h j) :
    hi D j%2^(precision n-(D.h j-D.h k))=hi D k/2^(D.h j-D.h k) := by
  have t := (tune a (s.2 j).1).2.1
  have b := (tune a (s.2 k).1).1
  have w : D.h j-D.h k≤precision n := by
    have := (s.2 j).1.2
    have := (s.2 k).1.1
    omega
  have e : prefixAt (X D j) (D.h k)=X D k :=
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (Nat.succ_le_succ l.le))
  have h := StripGateOverlap.overlap l w (by unfold valid span at b;omega) (X D j)
  rw [e] at h
  exact h

def Actual (n h m k : ℕ) (c : Code) (e : ℕ × ℕ) :=
  ∃ (D : Data n) (j r l : Fin (n+1)), eligible D ∧
    D.h j=h ∧ D.h r=m ∧ D.h l=k ∧ code D j r l=c ∧ (D.z j,D.v l)=e
def graph (n h m k : ℕ) (c : Code) :=
  (StripGateCore.gate n ×ˢ StripGateCore.gate n).filter (Actual n h m k c)

theorem middle {D E : Data n} (a : 5000≤n) (s : Ok D) (t : Ok E) {j r l J R L}
    (p : D.h r=E.h R) (c : code D j r l=code E J R L) :
    D.z r=E.z R ∧ D.v r=E.v R :=
  determine a s t p (congrArg (fun x : Code => x.1.2.1) c) (congrArg Prod.snd c)

theorem leftCount {h m k : ℕ} (a : 5000≤n) (l : m<h) (c : Code) :
    ((graph n h m k c).image Prod.fst).card ≤ 2^(h-m) := by
  let S := (graph n h m k c).image Prod.fst
  let B := 2^(precision n-(h-m))
  let f := fun z => U h (precision n) c.1.1 z
  have g (z) (s : z∈S) : ∃ (D : Data n) (j : Fin (n+1)), Ok D ∧ D.h j=h ∧ tag D j=c.1.1 ∧
      D.z j=z ∧ hi D j=f z ∧ f z%B=c.2/2^(h-m) := by
    obtain ⟨e,v,rfl⟩ := mem_image.mp s
    obtain ⟨D,j,r,y,u,p,q,_,t,rfl⟩ := (mem_filter.mp v).2
    have x := ok u
    have b : tag D j=c.1.1 := congrArg (fun s : Code => s.1.1) t
    have z := (recover a x j).1
    rw [p,b] at z
    refine ⟨D,j,x,p,b,rfl,z.symm,?_⟩
    have w := overlap a x (j:=j) (k:=r) (by omega)
    rw [p,q,show hi D r=c.2 from congrArg Prod.snd t,← z] at w
    exact w
  rw [← card_range (2^(h-m))]
  apply card_le_card_of_injOn (fun z => f z/B)
  · intro z s
    obtain ⟨D,j,u,p,_,_,e,_⟩ := g z s
    apply mem_range.mpr
    apply (Nat.div_lt_iff_lt_mul (show 0<B from Nat.two_pow_pos _)).mpr
    unfold B
    rw [← pow_add,← e]
    exact (small a u j).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  intro z s v t b
  obtain ⟨D,j,u,p,x,rfl,e,r⟩ := g z s
  obtain ⟨E,i,y,q,d,rfl,z',v'⟩ := g v t
  have w := Nat.mod_add_div (f (D.z j)) B
  dsimp only at b
  rw [r,← v',b,Nat.mod_add_div] at w
  exact (determine a u y (p.trans q.symm) (x.trans d.symm) (e.trans (w.symm.trans z'.symm))).1

theorem rightCount {h m k : ℕ} (a : 5000≤n) (l : k<m) (c : Code) :
    ((graph n h m k c).image Prod.snd).card ≤ 2^(m-k) := by
  let S := (graph n h m k c).image Prod.snd
  let B := 2^(m-k)
  let f := fun z => V k (precision n) c.1.2.2 z
  have g (z) (s : z∈S) : ∃ (D : Data n) (j : Fin (n+1)), Ok D ∧ D.h j=k ∧ tag D j=c.1.2.2 ∧
      D.v j=z ∧ hi D j=f z ∧ f z/B=c.2%2^(precision n-(m-k)) := by
    obtain ⟨e,v,rfl⟩ := mem_image.mp s
    obtain ⟨D,y,r,j,u,_,q,p,t,rfl⟩ := (mem_filter.mp v).2
    have x := ok u
    have b : tag D j=c.1.2.2 := congrArg (fun s : Code => s.1.2.2) t
    have z := (recover a x j).2
    rw [p,b] at z
    refine ⟨D,j,x,p,b,rfl,z.symm,?_⟩
    have w := overlap a x (j:=r) (k:=j) (by omega)
    rw [p,q,show hi D r=c.2 from congrArg Prod.snd t,← z] at w
    exact w.symm
  rw [← card_range (2^(m-k))]
  apply card_le_card_of_injOn (fun z => f z%B)
  · exact fun _ _ => mem_range.mpr (Nat.mod_lt _ (Nat.two_pow_pos _))
  intro z s v t b
  obtain ⟨D,j,u,p,x,rfl,e,r⟩ := g z s
  obtain ⟨E,i,y,q,d,rfl,z',v'⟩ := g v t
  have w := Nat.mod_add_div (f (D.v j)) B
  dsimp only at b
  rw [r,← v',b,Nat.mod_add_div] at w
  exact (determine a u y (p.trans q.symm) (x.trans d.symm) (e.trans (w.symm.trans z'.symm))).2

#print axioms middle
#print axioms leftCount
#print axioms rightCount
end
end StripTriGraph
