-- Lean 4.19.0 / 4.30.0-rc2. StableEntry + ForkCollision via StableEntry.
import StableEntry
namespace LastOdd
open CrossScale Clock24 FloorRoot PrimitiveRoots StableBasin GateTest Classical
def Free (a : Nat) := ∀ j, 0<j → run a j≠a
def Port (a j b : Nat) := b%2=1 ∧ b%3≠0 ∧ 3*b+1=2*(2^j*a)
def At (a x n j b : Nat) := Port a j b ∧ ∃ i, run x i=b ∧ n=i+1+j

theorem valid (a j : Nat) :
    (∃ b, Port a j b) ↔ (2^j*a)%9=2 ∨ (2^j*a)%9=8 := by
  constructor
  · rintro ⟨b,_,p,h⟩;exact (ForkCollision.unitArms h).mp p
  · intro u
    exact ⟨(2*(2^j*a)-1)/3,by omega,by omega,by omega⟩

theorem step {a j b : Nat} (p : Port a j b) : T b=2^j*a := by
  obtain ⟨o,_,h⟩ := p
  simp [T,o];omega

theorem tail {a j b : Nat} (p : Port a j b) (l : Nat) (q : l≤j) :
    run b (1+l)=2^(j-l)*a := by
  have h : run b 1=2^j*a := step p
  rw [shifted,h,show 2^j*a=2^l*(2^(j-l)*a) by rw [← Nat.mul_assoc,← Nat.pow_add,
    Nat.add_sub_of_le q],PrimitiveRoots.halve]

theorem hit {a j b : Nat} (p : Port a j b) : run b (1+j)=a := by
  simpa using tail p j (Nat.le_refl _)

theorem path {a x n j b : Nat} (h : At a x n j b) :
    run x n=a ∧ ∀ l≤j, run x (n-l)=2^l*a := by
  obtain ⟨p,i,e,rfl⟩ := h
  constructor
  · rw [Nat.add_assoc,shifted,e,hit p]
  · intro l g
    rw [show i+1+j-l=i+(1+(j-l)) by omega,shifted,e,tail p _ (by omega),
      show j-(j-l)=l by omega]

theorem uniqueTime {x a i j : Nat} (f : Free a) (h : run x i=a) (g : run x j=a) :
    i=j := by
  have l {i j : Nat} (p : run x i=a) (q : run x j=a) : j≤i := by
    apply Nat.le_of_not_lt
    intro b
    exact f (j-i) (by omega) (by rw [← p,← shifted,Nat.add_sub_of_le (by omega),q,p])
  exact Nat.le_antisymm (l g h) (l h g)

theorem lift {a x j b : Nat} (p : Port a j b) (e : Hits b x) :
    ∃ n, At a x n j b := by
  obtain ⟨i,w⟩ := e
  exact ⟨i+1+j,p,i,w,rfl⟩

theorem split {x a n : Nat} (u : x%3≠0) (h : run x n=a) :
    x=2^n*a ∨ ∃ j b, At a x n j b := by
  induction n generalizing a with
  | zero => left;simpa using h
  | succ n ih =>
    rw [run] at h
    have v := GateTest.unit x n u
    by_cases o : run x n%2=1
    · exact .inr ⟨0,run x n,⟨o,v,by simp [T,o] at h;rw [Nat.pow_zero,Nat.one_mul];omega⟩,n,rfl,rfl⟩
    have e : run x n=2*a := by unfold T at h;split at h <;> omega
    rcases ih e with r|⟨j,b,⟨w,y,c⟩,i,p,g⟩
    · exact .inl (by rw [r,Nat.pow_succ,Nat.mul_assoc])
    · exact .inr ⟨j+1,b,⟨w,y,by rw [Nat.pow_succ,Nat.mul_assoc];exact c⟩,i,p,by omega⟩

theorem unique {a x n j k b c : Nat} (p : At a x n j b) (q : At a x n k c) :
    j=k ∧ b=c := by
  have bound {j k b c : Nat} (p : At a x n j b) (q : At a x n k c) : k≤j := by
    apply Nat.le_of_not_lt
    intro w
    obtain ⟨u,i,e,r⟩ := p
    have y := (path q).2 (j+1) w
    rw [show n-(j+1)=i by omega,e,Nat.pow_succ,Nat.mul_right_comm] at y
    have := u.1
    omega
  have e := Nat.le_antisymm (bound q p) (bound p q)
  subst k
  have := p.1.2.2
  have := q.1.2.2
  exact ⟨rfl,by omega⟩

theorem disjoint {a j k b c x : Nat} (f : Free a) (p : Port a j b) (q : Port a k c)
    (h : Hits b x) (g : Hits c x) : j=k ∧ b=c := by
  obtain ⟨n,u⟩ := lift p h
  obtain ⟨m,v⟩ := lift q g
  have e := uniqueTime f (path u).1 (path v).1
  subst m;exact unique u v

theorem off {a j b : Nat} (f : Free a) (p : Port a j b) : ¬Hits b a := by
  rintro ⟨r,h⟩
  exact f (r+(1+j)) (by omega) (by rw [shifted,h,hit p])

theorem last {a x n : Nat} (m : Minimum a) (f : Free a) (u : x%3≠0)
    (e : run x n=a) :
    x=2^n*a ∨ ∃ j b, 1≤j ∧ a<b ∧ At a x n j b ∧ ¬Hits b a := by
  rcases split u e with p|⟨j,b,q⟩
  · exact .inl p
  have g := off f q.1
  have h := (outside m ⟨1+j,hit q.1⟩ q.1.2.1).2 0
  change a≤b at h
  have k : a<b := Nat.lt_of_le_of_ne h (fun v => g ⟨0,v⟩)
  have t : 1≤j := by
    by_cases l : j=0
    · have y := q.1.2.2
      rw [l,Nat.pow_zero,Nat.one_mul] at y;omega
    · omega
  exact .inr ⟨j,b,t,k,q,g⟩
#print axioms last
#print axioms disjoint
end LastOdd
