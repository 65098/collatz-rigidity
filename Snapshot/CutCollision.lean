import LandingLift
namespace CutCollision
open CrossScale Clock24 LandingLift

def Same (B x y : Nat) := ∃ a, Hits B x a ∧ Hits B y a
def Fresh (B x y : Nat) := Same B x y ∧ ∀ C>B, ¬ Same C x y
def Drops (n : Nat) := ∃ i, run n i < n
def Pair (B x y a : Nat) :=
  Hits (B+1) x (B+1) ∧ Hits (B+1) y a ∧ Hits B (B+1) a

theorem unique {B x a b : Nat} (p : Hits B x a) (q : Hits B x b) : a=b := by
  obtain ⟨i,u,ha,g⟩ := p
  obtain ⟨j,v,hb,h⟩ := q
  by_cases z : i<j
  · have := h i z; omega
  by_cases w : j<i
  · have := g j w;omega
  rw [show i=j by omega] at u
  omega

theorem route {D B x a : Nat} (d : D≤B) (h : Hits D x a) :
    ∃ b, Hits B x b ∧ Hits D b a := by
  obtain ⟨i,u,p,g⟩ := h
  have aux : ∀ j≤i, run x j ≤ B → ∃ s≤i, run x s≤B ∧ ∀ t<s, B<run x t := by
    intro j
    induction j using Nat.strongRecOn with
    | ind j ih =>
      intro e v
      by_cases z : ∃ t<j, run x t≤B
      · obtain ⟨t,m,r⟩ := z
        exact ih t m (by omega) r
      exact ⟨j,e,v,fun t m => Nat.lt_of_not_ge (fun w => z ⟨t,m,w⟩)⟩
  obtain ⟨j,e,l,r⟩ := aux i (by omega) (by omega)
  refine ⟨run x j,⟨j,rfl,l,r⟩,i-j,?_,p,?_⟩
  · rw [← shifted,Nat.add_sub_of_le e,u]
  intro k hk
  rw [← shifted]
  exact g _ (by omega)

theorem chain {D B x b a : Nat} (d : D≤B) (h : Hits B x b) (p : Hits D b a) :
    Hits D x a := by
  obtain ⟨i,e,_,l⟩ := h
  obtain ⟨j,f,q,r⟩ := p
  refine ⟨i+j,by rw [shifted,e,f],q,?_⟩
  intro t ht
  by_cases z : t<i
  · exact Nat.lt_of_le_of_lt d (l t z)
  rw [show t=i+(t-i) by omega,shifted,e]
  exact r _ (by omega)

theorem project {D B x y a b : Nat} (d : D≤B) (p : Hits D x a) (q : Hits D y b)
    (g : Same B x y) : a=b := by
  obtain ⟨v,i,j⟩ := g
  obtain ⟨w,r,s⟩ := route d p
  obtain ⟨t,h,k⟩ := route d q
  rw [unique r i] at s
  rw [unique h j] at k
  exact unique s k

theorem stay {B x a : Nat} (e : x≤B) (g : Hits B x a) : x=a :=
  unique ⟨0,rfl,e,by intro;omega⟩ g

theorem bounds {B x a : Nat} (p : Hits B x a) : a≤B := by
  obtain ⟨_,_,e,_⟩ := p;exact e

theorem classify (B x y : Nat) :
    Fresh B x y ↔ ∃ a, Pair B x y a ∨ Pair B y x a := by
  constructor
  · rintro ⟨⟨a,p,q⟩,f⟩
    obtain ⟨u,g,i⟩ := route (Nat.le_succ B) p
    obtain ⟨v,h,j⟩ := route (Nat.le_succ B) q
    have r := bounds g
    have s := bounds h
    have diff : u≠v := by
      intro e
      rw [e] at g
      exact f (B+1) (by omega) ⟨v,g,h⟩
    refine ⟨a,?_⟩
    by_cases w : u≤B
    · have t := stay w i
      by_cases b : v≤B
      · have := stay b j;omega
      rw [show v=B+1 by omega] at h j
      rw [t] at g
      exact Or.inr ⟨h,g,j⟩
    · have b : v≤B := by omega
      rw [show u=B+1 by omega] at g i
      rw [stay b j] at h
      exact Or.inl ⟨g,h,i⟩
  · have dir (x y a : Nat) (p : Pair B x y a) : Fresh B x y := by
      obtain ⟨i,j,g⟩ := p
      have z := bounds g
      exact ⟨⟨a,chain (Nat.le_succ B) i g,
        chain (Nat.le_succ B) j ⟨0,rfl,z,by intro;omega⟩⟩,
        fun C c h => by have := project c i j h;omega⟩
    rintro ⟨a,h|h⟩
    · exact dir x y a h
    obtain ⟨⟨v,i,j⟩,e⟩ := dir y x a h
    refine ⟨⟨v,j,i⟩,?_⟩
    rintro C c ⟨u,p,q⟩
    exact e C c ⟨u,q,p⟩
#print axioms classify

theorem start {B x : Nat} (p : x≤B) : Hits B x x := ⟨0,rfl,p,by intro;omega⟩

theorem next {B x a : Nat} (p : B<x) (h : Hits B (T x) a) : Hits B x a := by
  obtain ⟨i,e,z,u⟩ := h
  refine ⟨1+i,by rw [shifted];exact e,z,?_⟩
  intro j hj
  cases j with
  | zero => exact p
  | succ j => rw [Nat.add_comm j 1,shifted];exact u _ (by omega)

theorem anchor (x y w z : Nat) (p : Cross x y w z) : Fresh 4 x z ∧ Fresh 4 y z := by
  obtain ⟨i,j,_,t,_⟩ := p
  have e : Hits 5 7 5 := by
    refine ⟨7,by decide,by decide,?_⟩
    intro a ha
    rcases (show a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 by omega) with
      h|h|h|h|h|h|h <;> rw [h] <;> decide
  have f : Hits 5 8 4 := next (by decide) (start (by decide : T 8≤5))
  have g : Hits 4 5 4 := next (by decide) (next (by decide) (start (by decide : T (T 5)≤4)))
  have l := chain (by decide : 5≤8) t f
  exact ⟨(classify _ _ _).mpr ⟨4,Or.inl ⟨chain (by decide : 5≤8) i (start (by decide)),l,g⟩⟩,
    (classify _ _ _).mpr ⟨4,Or.inl ⟨chain (by decide : 5≤8) j e,l,g⟩⟩⟩

theorem actual {B x y : Nat} (p : Fresh B x y) : ∃ i j, run x i=run y j := by
  obtain ⟨a,⟨i,e,_⟩,⟨j,g,_⟩⟩ := p.1
  exact ⟨i,j,e.trans g.symm⟩

theorem descent (B : Nat) : Drops (B+1) ↔ ∃ a, Hits B (B+1) a := by
  constructor
  · rintro ⟨i,g⟩
    induction i using Nat.strongRecOn with
    | ind i ih =>
      by_cases e : ∃ j<i, run (B+1) j<B+1
      · obtain ⟨j,p,q⟩ := e
        exact ih j p q
      exact ⟨_,i,rfl,by omega,fun j h => Nat.lt_of_not_ge (fun t => e ⟨j,h,by omega⟩)⟩
  rintro ⟨a,i,e,h,_⟩
  exact ⟨i,by omega⟩

theorem supported (B a : Nat) (odd : (B+1)%2=1) (unit : (B+1)%3≠0)
    (p : Hits B (B+1) a) : B+1<2*a ∧ a≤B ∧ a%3≠0 := by
  have u (i : Nat) : run (B+1) i %3 ≠ 0 := by
    induction i with
    | zero => exact unit
    | succ i ih =>
      rw [run];unfold T;split <;> omega
  obtain ⟨i,e,h,t⟩ := p
  have q := u i
  rw [e] at q
  cases i with
  | zero => rw [run] at e;omega
  | succ i =>
    have w := t i (by omega)
    rw [run] at e
    unfold T at e
    split at e <;> omega

theorem gate (B : Nat) (odd : (B+1)%2=1) (unit : (B+1)%3≠0) :
    Drops (B+1) ↔ ∃ a, B+1<2*a ∧ a≤B ∧ a%3≠0 ∧
      ∀ x y, Hits (B+1) x (B+1) → Hits (B+1) y a → Fresh B x y := by
  constructor
  · intro p
    obtain ⟨a,h⟩ := (descent _).mp p
    obtain ⟨s,t,u⟩ := supported _ _ odd unit h
    exact ⟨a,s,t,u,fun x y e g => (classify _ _ _).mpr ⟨a,Or.inl ⟨e,g,h⟩⟩⟩
  rintro ⟨a,_,t,_,f⟩
  obtain ⟨b,i,_⟩ := (f (B+1) a (start (by omega)) (start (by omega))).1
  exact (descent _).mpr ⟨b,i⟩
#print axioms anchor
#print axioms gate
end CutCollision
