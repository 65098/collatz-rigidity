import SummitConflict

namespace SummitDichotomy
open CrossScale Clock24 GuardSparse GuardSwitch GateTest GuardSummit StableEntry

def Failures := ∀ B, ∃ a>B, Candidates a ∧ ∃ n, Family a n ∧
  a.log2<n ∧ ∃ d>n, ¬Check a d

def LargeCycles := ∀ B, ∃ z>B, ¬Converges z ∧ (∀ i, z≤run z i) ∧
  ∃ t>0, run z t=z

theorem repeated {a M : Nat} (h : ∀ i, run a i≤M) :
    ∃ i j, i<j ∧ run a i=run a j := by
  apply Classical.byContradiction
  intro no
  have last (v : Nat) : ∃ b, ∀ i, run a i=v → i≤b := by
    by_cases p : ∃ t, run a t=v
    · obtain ⟨t,e⟩ := p
      exact ⟨t,fun i f => Nat.le_of_not_gt fun l => no ⟨t,i,l,e.trans f.symm⟩⟩
    · exact ⟨0,fun i e => False.elim (p ⟨i,e⟩)⟩
  obtain ⟨b,q⟩ := PairTrace.bound (fun v i => run a i=v) last M
  exact Nat.not_succ_le_self b (q _ (h (b+1)) (b+1) rfl)

theorem cycle {a M : Nat} (ha : 1<a) (u : a%3≠0) (g : Guard a a)
    (h : ∀ i, run a i≤M) :
    ∃ z, a≤z ∧ ¬Converges z ∧ (∀ i, z≤run z i) ∧ ∃ t>0, run z t=z := by
  obtain ⟨i,j,l,e⟩ := repeated h
  have r := GuardRepeat.periodic l e
  obtain ⟨z,⟨k,f⟩,m⟩ := FloorUnion.least (P:=fun z => ∃ k, run (run a i) k=z)
    ⟨_,0,rfl⟩
  have w : run a (i+k)=z := by rw [shifted,f]
  have b := g (i+k) _ 0 (GateTest.unit a (i+k) u) rfl
  rw [w] at b
  have low (n : Nat) : z≤run z n := m _ ⟨k+n,by rw [shifted,f]⟩
  refine ⟨z,b,?_,low,j-i,by omega,?_⟩
  · rintro ⟨t,p⟩
    have := low t
    omega
  · rw [← f,← shifted,Nat.add_comm,shifted,r]

/-- Failure occurs beyond even the summit exponent. A bounded guarded
alternative instead forces an actual cycle minimum above the given bound. -/
theorem alternative : Failures ∨ LargeCycles := by
  by_cases h : Failures
  · exact .inl h
  right
  unfold Failures at h
  obtain ⟨L,no⟩ := Classical.not_forall.mp h
  intro B
  obtain ⟨a,b,c,bad,n,f⟩ := SummitConflict.unbounded (B+L)
  have g : Guard a a := by
    apply pass.mpr
    intro d
    apply Classical.byContradiction
    intro fail
    have q : a.log2<n := (Nat.log2_lt (by have := f.1;omega : a≠0)).mpr f.2.2.1
    have l : n<d := Nat.lt_of_not_ge fun p => fail (finite f.2.2.2.2.2.1 d p)
    exact no ⟨a,by omega,c,n,f,q,d,l,fail⟩
  obtain ⟨M,p⟩ := bad.resolve_left (fun v => v g)
  obtain ⟨z,l,w⟩ := cycle f.1 f.2.1 g p
  exact ⟨z,by omega,w⟩

theorem failures (h : ¬CycleArms.Exotic) : Failures := by
  rcases alternative with f|c
  · exact f
  obtain ⟨z,p,b,_,t,l,e⟩ := c 0
  exact False.elim (h ⟨z,t,p,l,e,b⟩)

end SummitDichotomy
