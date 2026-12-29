import CutCollision
namespace SixReturn
open CrossScale Clock24 LandingLift CutCollision JointReturn

def R (t : Nat) := 128*t+30
def nextR (t : Nat) := 81*t+20
def exitX (t : Nat) := 128*t+20
def mid (t : Nat) := 9*t+2
def low (t : Nat) := 6*t+1

theorem renewal (t : Nat) :
    run (R t) 7=nextR t ∧ run (R t+6) 7=nextR t+6 ∧ nextR t<R t ∧
    ∀ i<7, nextR t≤4*run (R t) i ∧ nextR t≤4*run (R t+6) i := by
  have eq : R t+6=128*t+36 := by unfold R;omega
  rw [eq]
  refine ⟨(spec 7 128 30 81 20 4 t (by decide) (by decide)).1,
    (spec 7 128 36 81 26 4 t (by decide) (by decide)).1,by unfold R nextR;omega,?_⟩
  intro i hi
  have g (b : Nat) (p : b=30 ∨ b=36) : nextR t≤4*run (128*t+b) i := by
    have l : (List.range 7).all (fun j => decide (24≤(state j 128 b).1 ∧ 7≤(state j 128 b).2.1))=true := by
      rcases p with h|h <;> rw [h] <;> decide
    have e : 24≤(state i 128 b).1 ∧ 7≤(state i 128 b).2.1 :=
      of_decide_eq_true (List.all_eq_true.mp l i (List.mem_range.mpr hi))
    rw [(affine i 128 b t (Nat.pow_dvd_pow 2 (show i≤7 by omega))).1]
    have := Nat.mul_le_mul_right t e.1
    unfold nextR;omega
  exact ⟨g _ (Or.inl rfl),g _ (Or.inr rfl)⟩

theorem exitCuts (t : Nat) (pt : 0<t) :
    First (mid t) (exitX t) 6 (low t) ∧ First (mid t) (exitX t+6) 7 (mid t) ∧
    T (low t)=mid t ∧ 4*mid t<exitX t := by
  have eq : exitX t+6=128*t+26 := by unfold exitX;omega
  rw [eq]
  have g (i b n : Nat) (p : (b=20 ∧ n=6) ∨ (b=26 ∧ n=7)) (h : i<n) :
      mid t<run (128*t+b) i := by
    have l : (List.range n).all (fun j => decide (12≤(state j 128 b).1 ∧ 2≤(state j 128 b).2.1))=true := by
      rcases p with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
    have e : 12≤(state i 128 b).1 ∧ 2≤(state i 128 b).2.1 :=
      of_decide_eq_true (List.all_eq_true.mp l i (List.mem_range.mpr h))
    rw [(affine i 128 b t (Nat.pow_dvd_pow 2 (show i≤7 by omega))).1]
    have := Nat.mul_le_mul_right t e.1
    unfold mid;omega
  refine ⟨⟨(spec 6 128 20 6 1 1 t (by decide) (by decide)).1,by unfold low mid;omega,
    fun i h => g i 20 6 (by omega) h⟩,
    ⟨(spec 7 128 26 9 2 2 t (by decide) (by decide)).1,by omega,fun i h => g i 26 7 (by omega) h⟩,
    by unfold T low mid;split <;> omega,by unfold mid exitX;omega⟩

inductive Tracked : Nat → Nat → Nat → Prop
  | init (x : Nat) : Tracked 0 x x
  | more {j x t : Nat} : Tracked j x (R t) → Tracked (j+1) x (nextR t)

theorem history {j x y : Nat} (p : Tracked j x y) :
    run x (7*j)=y ∧ run (x+6) (7*j)=y+6 ∧
    ∀ i<7*j, y≤4*run x i ∧ y≤4*run (x+6) i := by
  induction p with
  | init x => simp [run]
  | @more j x t p ih =>
    obtain ⟨a,b,g⟩ := ih
    obtain ⟨c,d,e,f⟩ := renewal t
    rw [Nat.mul_succ,shifted,shifted (x+6),a,b,c,d]
    refine ⟨rfl,rfl,?_⟩
    intro i hi
    by_cases h : i<7*j
    · have := g i h;omega
    rw [show i=7*j+(i-7*j) by omega,shifted,shifted (x+6),a,b]
    exact f _ (by omega)

theorem prefixCut {x y j M i b : Nat} (g : run x j=y) (h : ∀ s<j, M<run x s)
    (f : First M y i b) : First M x (j+i) b := by
  refine ⟨by rw [shifted,g];exact f.1,f.2.1,?_⟩
  intro s p
  by_cases l : s<j
  · exact h s l
  rw [show s=j+(s-j) by omega,shifted,g]
  exact f.2.2 _ (by omega)

def Rescue (j x : Nat) :=
  ∃ t>0, First (mid t) x (7*j+6) (low t) ∧
    First (mid t) (x+6) (7*j+7) (mid t) ∧
    (∀ B≥mid t, ¬ Same B x (x+6)) ∧ run x (7*j+7)=run (x+6) (7*j+7)

theorem rescue {j x t : Nat} (p : Tracked j x (exitX t)) (pt : 0<t) : Rescue j x := by
  obtain ⟨a,b,g⟩ := history p
  obtain ⟨u,v,w,z⟩ := exitCuts t pt
  have e := prefixCut a (M:=mid t) (by intro i hi;have := g i hi;omega) u
  have f := prefixCut b (M:=mid t) (by intro i hi;have := g i hi;omega) v
  refine ⟨t,pt,e,f,?_,?_⟩
  · intro B h l
    have := project h (show Hits (mid t) x (low t) from ⟨_,e⟩)
      (show Hits (mid t) (x+6) (mid t) from ⟨_,f⟩) l
    unfold low mid at this;omega
  · rw [f.1,show 7*j+7=7*j+6+1 by omega,run,e.1,w]

def Cell (j A C : Nat) := ∀ u, Tracked j (A+128^j*u) (C+81^j*u)

theorem oddInverse (j : Nat) : ∃ k, 81^j*49^j=128*k+1 := by
  induction j with
  | zero => exact ⟨0,by decide⟩
  | succ j ih =>
    obtain ⟨k,g⟩ := ih
    refine ⟨3969*k+31,?_⟩
    rw [Nat.pow_succ,Nat.pow_succ,Nat.mul_mul_mul_comm,g];omega

theorem slot (j C s : Nat) (hs : s<128) :
    ∃ r<128, ∃ t, C+81^j*r=128*t+s := by
  obtain ⟨k,e⟩ := oddInverse j
  let d := s+128-C%128
  let r := (49^j*d)%128
  have m : (C+81^j*r)%128=s := by
    unfold r
    rw [Nat.add_mod,Nat.mul_mod, Nat.mod_mod,← Nat.mul_mod,← Nat.mul_assoc,e,
      Nat.add_mul,Nat.one_mul,Nat.mul_assoc, Nat.mul_add_mod_self_left,← Nat.add_mod,
      Nat.add_mod C d,← Nat.add_mod_mod]
    unfold d;omega
  refine ⟨r,Nat.mod_lt _ (by decide),(C+81^j*r)/128,?_⟩
  have := Nat.mod_add_div (C+81^j*r) 128
  omega

theorem conditional (j A C : Nat) (h : Cell j A C) :
    ∃ r<128, (∀ u>0, Rescue j (A+128^j*(r+128*u))) ∧
    ∃ s<128, s≠r ∧ ∃ D, Cell (j+1) (A+128^j*s) D := by
  obtain ⟨r,hr,b,p⟩ := slot j C 20 (by decide)
  obtain ⟨s,hs,c,q⟩ := slot j C 30 (by decide)
  refine ⟨r,hr,?_,s,hs,?_,nextR c,?_⟩
  · intro u hu
    have a := h (r+128*u)
    rw [Nat.mul_add (81^j),← Nat.add_assoc,p,Nat.mul_left_comm (81^j) 128] at a
    have e : 128*b+20+128*(81^j*u)=exitX (b+81^j*u) := by unfold exitX;omega
    rw [e] at a
    exact rescue a (Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.pow_pos (by decide)) hu) (Nat.le_add_left _ _))
  · intro v;rw [v] at q;omega
  · intro u
    have a := h (s+128*u)
    rw [Nat.mul_add (81^j),← Nat.add_assoc,q,Nat.mul_left_comm (81^j) 128,
      show 128*c+30+128*(81^j*u)=R (c+81^j*u) by unfold R;omega] at a
    have w := Tracked.more a
    rw [Nat.mul_add (128^j),← Nat.add_assoc,← Nat.mul_assoc (128^j),← Nat.pow_succ,
      show nextR (c+81^j*u)=nextR c+81^(j+1)*u by
        unfold nextR;rw [Nat.pow_succ,Nat.mul_comm (81^j) 81,Nat.mul_assoc];omega] at w
    exact w

theorem arbitrary (j : Nat) : ∃ A C, Cell j A C := by
  induction j with
  | zero => exact ⟨0,0,fun u => Tracked.init _⟩
  | succ j ih =>
    obtain ⟨A,C,h⟩ := ih
    obtain ⟨_,_,_,s,_,_,d,e⟩ := conditional _ _ _ h
    exact ⟨_,d,e⟩
#print axioms conditional
#print axioms arbitrary
end SixReturn
