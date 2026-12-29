-- Lean 4.19.0. Requires PairCycle. Independent of density assumptions.
import PairCycle
namespace CycleArms
open CrossScale Clock24 FloorRoot PairTrace GateTest

theorem trans {a b c : Nat} (p : Hits b a) (q : Hits c b) : Hits c a := by
  obtain ⟨i,h⟩ := p
  obtain ⟨j,g⟩ := q
  exact ⟨i+j,by rw [shifted,h,g]⟩

-- A point cannot have two different incoming edges on its cycle.
theorem off {u z : Nat} (o : u%2=1) (e : T u=z) (h : Hits u z) :
    ¬Hits (2*z) z := by
  rintro ⟨j,b⟩
  obtain ⟨i,a⟩ := h
  have r : run z (i+1)=z := by rw [run,a,e]
  have s : run z (j+1)=z := by rw [run,b];simp [T]
  have w : run z (i+1+j)=run z (j+1+i) := by rw [show i+1+j=j+1+i by omega]
  rw [shifted,r,shifted z (j+1),s,b,a] at w
  omega

theorem entry {x y z v i j : Nat} (p : run x i=2*z) (q : run y j=2*v)
    (a : ¬Hits (2*z) z) (b : ¬Hits (2*v) v)
    (f : Hits z v) (g : Hits v z) (e : z≠v) :
    First x y (i+1) := by
  have u : run x (i+1)=z := by rw [run,p];simp [T]
  have w : run y (j+1)=v := by rw [run,q];simp [T]
  refine ⟨by rw [u];exact trans ⟨j+1,w⟩ f,?_⟩
  rintro k l ⟨r,h⟩
  have m : run y (r+(i-k))=2*z := by rw [shifted,h,← shifted,Nat.add_sub_of_le (by omega),p]
  rcases Nat.lt_trichotomy (r+(i-k)) j with s|s|s
  · apply b
    apply trans f
    have y1 : run (2*z) (j-(r+(i-k)))=2*v := by
      rw [← m,← shifted,Nat.add_sub_of_le (by omega),q]
    obtain ⟨n,t⟩ : ∃ n, j-(r+(i-k))=1+n := ⟨j-(r+(i-k))-1,by omega⟩
    rw [t,shifted,show run (2*z) 1=z by simp [run,T]] at y1
    exact ⟨n,y1⟩
  · rw [s,q] at m;omega
  · apply a
    apply trans g
    exact ⟨r+(i-k)-(j+1),by rw [← w,← shifted,Nat.add_sub_of_le (by omega),m]⟩

theorem branch (u : Nat) (o : u%2=1) :
    ∃ b, b%2=1 ∧ b%3≠0 ∧ Hits (2*T u) b := by
  have h (v : Nat) (r : v%2=1) : run (4*v+1) 2=2*T v := by
    simp only [run,T]
    split <;> split <;> split <;> omega
  by_cases g : (4*u+1)%3=0
  · refine ⟨4*(4*u+1)+1,by omega,by omega,4,?_⟩
    rw [show 4=2+2 by decide,shifted,h _ (by omega)]
    exact (show run (2*T (4*u+1)) 2=run (4*u+1) 2 by simp only [run];rw [show T (2*T (4*u+1))=T (4*u+1) by simp [T]]).trans (h u o)
  · exact ⟨4*u+1,by omega,g,2,h u o⟩

def Rectangle (z v : Nat) := ∃ b c, b%2=1 ∧ b%3≠0 ∧ c%2=1 ∧ c%3≠0 ∧
  ∀ x y, Hits b x → Hits c y → ∃ i j, First x y i ∧ First y x j ∧ run x i=z ∧ run y j=v

theorem rectangle {u w : Nat} (o : u%2=1) (r : w%2=1) (ne : u≠w)
    (g : Hits u (T w)) (f : Hits w (T u)) :
    T u≠T w ∧ Rectangle (T u) (T w) := by
  have e : T u≠T w := by simp [T,o,r];omega
  have a : Hits (T u) (T w) := trans g ⟨1,rfl⟩
  have b : Hits (T w) (T u) := trans f ⟨1,rfl⟩
  have m := off o rfl (trans b g)
  have n := off r rfl (trans a f)
  obtain ⟨x,h,i,l⟩ := branch u o
  obtain ⟨y,s,j,k⟩ := branch w r
  refine ⟨e,x,y,h,i,s,j,?_⟩
  intro v z p q
  obtain ⟨t,d⟩ := trans p l
  obtain ⟨t',d'⟩ := trans q k
  refine ⟨_,_,entry d d' m n a b e,entry d' d n m b a (Ne.symm e),?_,?_⟩
  · rw [run,d];simp [T]
  · rw [run,d'];simp [T]

theorem oddNext (x : Nat) (p : 0<x) :
    ∃ y t, y%2=1 ∧ run x t=y ∧ x=2^t*y := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases g : x%2=0
    · obtain ⟨y,t,r,e,h⟩ := ih (x/2) (by omega) (by omega)
      refine ⟨y,1+t,r,by rw [shifted,show run x 1=x/2 by simp [run,T,g],e],?_⟩
      rw [Nat.pow_add,Nat.mul_assoc,← h];omega
    · exact ⟨x,0,by omega,rfl,by simp⟩

def Exotic := ∃ x t, 0<x ∧ 0<t ∧ run x t=x ∧ ¬Converges x

theorem reverse {x t : Nat} (p : 0<t) (e : run x t=x) (n : Nat) :
    Hits x (run x n) := by
  have r (k : Nat) : run x (k*t)=x := by
    induction k with
    | zero => simp [run]
    | succ k ih => rw [Nat.succ_mul,shifted,ih,e]
  have l := Nat.mul_le_mul_left n p
  rw [Nat.mul_one] at l
  exact ⟨n*t-n,by rw [← shifted,Nat.add_sub_of_le l,r]⟩

theorem strong (h : Exotic) : ∃ z v, z≠v ∧ Rectangle z v := by
  obtain ⟨x,t,p,l,e,b⟩ := h
  obtain ⟨u,i,o,g,_⟩ := oddNext x p
  have pos : 1<u := by
    have a := GateTest.pos x i p
    rw [g] at a
    have ne : u≠1 := fun f => b ⟨i,g.trans f⟩
    omega
  obtain ⟨w,j,r,f,d⟩ := oddNext (T u) (by simp [T,o];omega)
  have a : Hits u (T w) := by
    have v : run x (i+1+j+1)=T w := by rw [run,shifted,run,g];exact congrArg T f
    have k := reverse l e (i+1+j+1)
    rw [v] at k
    exact trans k ⟨i,g⟩
  have m : u≠w := by
    intro k
    rw [← k] at d
    have q : 3*u+1=2^(j+1)*u := by
      rw [Nat.pow_succ,Nat.mul_comm _ 2,Nat.mul_assoc,← d];simp [T,o];omega
    by_cases s : j=0
    · subst j;simp at q;omega
    · have z := Nat.mul_le_mul_right u (Nat.pow_le_pow_right (by decide : 0<2) (show 2≤j+1 by omega))
      omega
  exact ⟨_,_,rectangle o r m a ⟨j,f⟩⟩
#print axioms strong
end CycleArms

namespace CycleArms
open CrossScale Clock24 FloorRoot PairTrace GateTest

def Mismatch (x y : Nat) :=
  ∃ i j, First x y i ∧ First y x j ∧ run x i≠run y j

theorem notOne {x y i j : Nat} (p : First x y i) (l : 1<x)
    (a : run x i=1) (b : run y j=2) : False := by
  cases i with
  | zero => rw [run] at a;omega
  | succ i =>
    apply p.2 i (by omega)
    refine ⟨j,?_⟩
    rw [run] at a
    unfold T at a;split at a <;> omega

theorem tiny {x t : Nat} (l : 0<t) (p : run x t=x) (g : Converges x) :
    x=1 ∨ x=2 := by
  obtain ⟨i,h⟩ := g
  obtain ⟨j,e⟩ := reverse l p i
  rw [h] at e
  have u (n : Nat) : run 1 n=1 ∨ run 1 n=2 := by
    induction n with
    | zero => exact Or.inl rfl
    | succ n ih =>
      rw [run]
      rcases ih with r|r <;> rw [r] <;> decide
  rw [← e]
  exact u j

theorem criterion {x y : Nat} (l : 1<x) (r : 1<y) (f : Mismatch x y) : Exotic := by
  obtain ⟨i,j,p,q,n⟩ := f
  obtain ⟨u,v,c,d,_,_,a,b⟩ := PairCycle.cycle p q n
  have g := GateTest.pos x i (by omega)
  have h := GateTest.pos y j (by omega)
  by_cases s : Converges (run x i)
  · by_cases t : Converges (run y j)
    · rcases tiny (by omega) a s with e|e <;> rcases tiny (by omega) b t with z|z
      · omega
      · exact False.elim (notOne p l e z)
      · exact False.elim (notOne q r z e)
      · omega
    · exact ⟨_,_,h,by omega,b,t⟩
  · exact ⟨_,_,g,by omega,a,s⟩
#print axioms criterion
end CycleArms
