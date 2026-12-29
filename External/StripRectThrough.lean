-- Lean 4.30.0-rc2. All cells use surviving tables and can be extended again.
import StripRectScale
import StripTriCommon
import ForestTriRight
import ForestTriSpan
namespace StripRectThrough
open StripTriGraph StripTriRound StripRectFilter StripRectPrice StripRectScale
open StripTriNetwork ForestGateFamily ForestLateTable GuardDualTable
open ForestTriUnique GateTest Finset Classical Filter
noncomputable section
variable {n : ℕ} {S : Finset ℕ} {D : ℕ → Data n}
def ready (S : Finset ℕ) (D : ℕ → Data n) := kept pattern S D
def cells (F : Data n) (j r k : Fin (n+1)) :=
  active (G n) (history pattern n) (F.h j) (F.h r) (F.h k) (code F j r k)

theorem forced (bad : ∃ x, 0<x ∧ ¬Converges x) :
    ∃ᶠ n in atTop, ∃ (S : Finset ℕ) (D : ℕ → Data n), ready S D :=
  StripRectPrice.forced pattern forceShape bad

theorem subset (F : Data n) (j r k) : cells F j r k ⊆ slice F j r k := by
  intro e m
  obtain ⟨f,W,E,g,_,p⟩ := Finset.mem_filter.mp m
  exact Finset.mem_filter.mpr ⟨f,W,E,g.1,g.2,p⟩

def Box (F : Data n) (j r k : Fin (n+1)) (L R : Finset ℕ) :=
  F.z j ∈ L ∧ F.v k ∈ R ∧ L.card=n.sqrt ∧
    2^(F.h r-F.h k-n/4)≤R.card ∧ L ×ˢ R ⊆ cells F j r k

theorem box (a : 5000≤n) (g : ready S D) {i} (u : i∈S) {j r k}
    (b : (D i).h k<(D i).h r) (l : (D i).h r<(D i).h j)
    (w : wide n ((D i).h j) ((D i).h r) ((D i).h k)) :
    ∃ L R, Box (D i) j r k L R := by
  obtain ⟨T,e,m,p⟩ := through pattern a g u b l
  obtain ⟨L,R,t,z,rfl⟩ := p w
  obtain ⟨x,y⟩ := mem_product.mp m
  exact ⟨L,R,x,y,t,z,e⟩

theorem lift {F : Data n} {j r k} {L R} (w : Box F j r k L R) {z v} (x : z∈L) (y : v∈R) :
    ∃ (W : Finset ℕ) (E : ℕ → Data n), ready W E ∧
      Inside W E (F.h j) (F.h r) (F.h k) (code F j r k) (z,v) := by
  have e : (z,v)∈L ×ˢ R := mem_product.mpr ⟨x,y⟩
  obtain ⟨W,E,t,b,f⟩ := (Finset.mem_filter.mp (w.2.2.2.2 e)).2
  exact ⟨W,E,⟨t,b⟩,f⟩

theorem sameCells {F : Data n} {j r k} {L R} (w : Box F j r k L R)
    {z v} (x : z∈L) (y : v∈R) :
    ∃ (W : Finset ℕ) (E : ℕ → Data n), ready W E ∧
      ∃ i∈W, ∃ a b c, (E i).h a=F.h j ∧ (E i).h b=F.h r ∧ (E i).h c=F.h k ∧
        code (E i) a b c=code F j r k ∧ (E i).z a=z ∧ (E i).v c=v ∧ Box (E i) a b c L R := by
  obtain ⟨W,E,t,i,u,a,b,c,p,q,s,d,f⟩ := lift w x y
  obtain ⟨A,B⟩ := Prod.mk.inj f
  refine ⟨W,E,t,i,u,a,b,c,p,q,s,d,A,B,by rwa [A],by rwa [B],w.2.2.1,?_,?_⟩
  · rw [q,s];exact w.2.2.2.1
  rw [cells,p,q,s,d]
  exact w.2.2.2.2

theorem unique (a : 5000≤n) (g : ready S D) {h m k c e f}
    (r : Inside S D h m k c e) (t : Inside S D h m k c f) : e=f := by
  obtain ⟨i,u,j,b,l,w,x,y,z,rfl⟩ := r
  obtain ⟨i',u',j',b',l',w',x',y',z',rfl⟩ := t
  exact ForestTriUnique.edge a g.1.1.1.1 u u' (w.trans w'.symm)
    (x.trans x'.symm) (y.trans y'.symm) (z.trans z'.symm)

theorem allRows (bad : ∃ x, 0<x ∧ ¬Converges x) :
    ∃ᶠ n in atTop, ∃ (S : Finset ℕ) (D : ℕ → Data n) (j r k : Fin (n+1))
      (L R : ℕ → Finset ℕ), ready S D ∧
      ∀ i∈S, (D i).h k<(D i).h r ∧ (D i).h r<(D i).h j ∧
        n/2≤(D i).h j-(D i).h r ∧ n/2≤(D i).h r-(D i).h k ∧
        Box (D i) j r k (L i) (R i) := by
  apply ((forced bad).and_eventually (eventual.and (eventually_ge_atTop 5000))).mono
  rintro n ⟨⟨S,D,g⟩,w,a⟩
  obtain ⟨i,u⟩ := card_pos.mp ((Nat.two_pow_pos _).trans_le g.1.1.2.2)
  have h := g.1.1.1.1.1.1.1
  obtain ⟨j,r,k,b,l,v,z⟩ := ForestTriSpan.span (by omega : 2≤n) (h.1 i u)
  have f (x) (p : x∈S) :
      ∃ L R, (D x).h k<(D x).h r ∧ (D x).h r<(D x).h j ∧
        n/2≤(D x).h j-(D x).h r ∧ n/2≤(D x).h r-(D x).h k ∧ Box (D x) j r k L R := by
    have t := h.2.1 i u x p
    rw [(t j).1,(t r).1] at l v
    rw [(t k).1,(t r).1] at b z
    obtain ⟨L,R,e⟩ := box a g p b l (w _ ((h.1 x p).2 j).1 _ _ v z)
    exact ⟨L,R,b,l,v,z,e⟩
  choose! L R H using f
  exact ⟨S,D,j,r,k,L,R,g,H⟩

#print axioms forced
#print axioms box
#print axioms sameCells
#print axioms unique
#print axioms allRows
end
end StripRectThrough
