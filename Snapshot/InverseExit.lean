import FloorVisits
/- Lean 4.19.0, CollatzResearch core with FloorVisits.
The high exit is the FIRST ODD value above A after a low visit. -/
namespace InverseExit
open CrossScale Clock24 ChargeLanding FloorVisits

def High (A a : Nat) := A < a ∧ a%2=1
def FirstHigh (A y a t : Nat) :=
  run y t=a ∧ High A a ∧ ∀ j<t, ¬High A (run y j)
def Bill (L A K x a : Nat) :=
  ∃ b i t, Landing L x b i ∧ FirstHigh A b a t ∧ odds x i + odds b t=K

theorem lowUnique {L y b c i j : Nat} (p : Landing L y b i)
    (q : Landing L y c j) : i=j ∧ b=c := by
  rcases (show i<j ∨ i=j ∨ j<i by omega) with l|l|l
  · have := q.2.2 i l
    rw [p.1] at this
    have := p.2.1
    omega
  · subst j
    exact ⟨rfl,p.1.symm.trans q.1⟩
  · have := p.2.2 j l
    rw [q.1] at this
    have := q.2.1
    omega

theorem highUnique {A y a b i j : Nat} (p : FirstHigh A y a i)
    (q : FirstHigh A y b j) : i=j ∧ a=b := by
  rcases (show i<j ∨ i=j ∨ j<i by omega) with l|l|l
  · exact False.elim (q.2.2 i l (by rw [p.1];exact p.2.1))
  · subst j
    exact ⟨rfl,p.1.symm.trans q.1⟩
  · exact False.elim (p.2.2 j l (by rw [q.1];exact q.2.1))

theorem billUnique {A L K J x a b : Nat} (p : Bill L A K x a)
    (q : Bill L A J x b) : K=J ∧ a=b := by
  obtain ⟨u,i,t,g,f,k⟩ := p
  obtain ⟨v,j,s,h,e,r⟩ := q
  obtain ⟨rfl,rfl⟩ := lowUnique g h
  obtain ⟨rfl,rfl⟩ := highUnique f e
  exact ⟨k.symm.trans r,rfl⟩

theorem lift {A L K x y a d : Nat} (lo : L<x) (p : Landing x y x d)
    (q : Bill L A K x a) : Bill L A (odds y d+K) y a := by
  obtain ⟨b,i,t,h,e,k⟩ := q
  refine ⟨b,d+i,t,⟨by rw [shifted,p.1,h.1],h.2.1,?_⟩,e,?_⟩
  · intro j u
    by_cases l : j<d
    · exact Nat.lt_trans lo (p.2.2 j l)
    · have w := h.2.2 (j-d) (by omega)
      rwa [← p.1,← shifted,Nat.add_sub_of_le (by omega)] at w
  · rw [splitOdds,p.1,Nat.add_assoc,k]

theorem strictlyMore {x y i j : Nat} (p : run y i=x) (o : x%2=1) (l : i<j) :
    odds y i < odds y j := by
  have k := splitOdds y (i+1) (j-(i+1))
  rw [Nat.add_sub_of_le (by omega),odds,p,o] at k
  omega

-- No source can pay two different terms at the same odd depth, even
-- with different recorded exit targets or different first low times.
theorem disjoint {A L K x u y a b i j : Nat}
    (lx : L<x) (lu : L<u) (ox : x%2=1) (ou : u%2=1)
    (p : Landing x y x i) (q : Landing u y u j)
    (f : Bill L A K x a) (g : Bill L A K u b) : x=u ∧ a=b := by
  obtain ⟨k,h⟩ := billUnique (lift lx p f) (lift lu q g)
  have l : i=j := by
    rcases (show i<j ∨ i=j ∨ j<i by omega) with r|r|r
    · have := strictlyMore p.1 ox r;omega
    · exact r
    · have := strictlyMore q.1 ou r;omega
  subst j
  exact ⟨p.1.symm.trans q.1,h⟩

-- If the first landing at x is prescribed, a cut at B must be on
-- the correct side of that visit. Labels may be far apart in time.
theorem bracket {B x b y i j : Nat} (p : Landing x y x i) (q : Landing B y b j) :
    (x ≤ B → j ≤ i) ∧ (B < x → i ≤ j) := by
  constructor
  · intro l
    by_cases h : i<j
    · have := q.2.2 i h
      rw [p.1] at this
      omega
    omega
  · intro l
    by_cases h : j<i
    · have := p.2.2 j h
      rw [q.1] at this
      have := q.2.1
      omega
    omega

#print axioms bracket
#print axioms disjoint
end InverseExit
