import GuardSwitch

namespace GuardRepeat
open GateTest GuardSwitch Clock24 CrossScale FloorRoot

/-- A repeated segment reduces every later time to a time before the repeat. -/
theorem reduce {a i j : Nat} (lt : i<j) (e : run a i=run a j) (n : Nat) :
    ∃ k<j, run a k=run a n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases l : n<j
    · exact ⟨n,l,rfl⟩
    obtain ⟨k,h,q⟩ := ih (i+(n-j)) (by omega)
    refine ⟨k,h,q.trans ?_⟩
    rw [shifted,e,← shifted,Nat.add_sub_of_le (by omega)]

theorem nonconverges {a d i j : Nat} (ha : 1<a) (c : Check a d)
    (lt : i<j) (le : j≤d) (e : run a i=run a j) : ¬Converges a := by
  rintro ⟨n,h⟩
  obtain ⟨k,l,v⟩ := reduce lt e n
  exact c 1 ha (by decide) 0 (by omega) k (by omega) (v.trans h).symm

theorem lower {a d i j : Nat} (u : a%3≠0) (c : Check a d)
    (lt : i<j) (le : j≤d) (e : run a i=run a j) (n : Nat) : a≤run a n := by
  obtain ⟨k,l,v⟩ := reduce lt e n
  exact Nat.le_of_not_gt fun h => c _ h (GateTest.unit a n u) 0 (by omega) k (by omega) v.symm

theorem periodic {a i j : Nat} (lt : i<j) (e : run a i=run a j) :
    run (run a i) (j-i)=run a i := by
  rw [← shifted,Nat.add_sub_of_le (by omega),← e]

theorem exotic {a d i j : Nat} (ha : 1<a) (u : a%3≠0) (c : Check a d)
    (lt : i<j) (le : j≤d) (e : run a i=run a j) : CycleArms.Exotic := by
  have h := lower u c lt le e i
  refine ⟨run a i,j-i,by omega,by omega,periodic lt e,?_⟩
  rintro ⟨n,r⟩
  exact nonconverges ha c lt le e ⟨i+n,by rw [shifted,r]⟩

/-- A positive first index alone does not exclude a return to the start. -/
theorem split {a i j : Nat} (lt : i<j) (e : run a i=run a j) :
    (i=0 ∧ run a j=a) ∨
    (0<i ∧ ((∃ t, 0<t ∧ run a t=a) ∨ LastOdd.Free a) ∧
      run (run a i) (j-i)=run a i) := by
  by_cases z : i=0
  · exact .inl ⟨z,by simpa [z,run] using e.symm⟩
  refine .inr ⟨by omega,?_,periodic lt e⟩
  by_cases h : ∃ t, 0<t ∧ run a t=a
  · exact .inl h
  · exact .inr fun t p r => h ⟨t,p,r⟩

/-- Minimality among all unit predecessors of the cycle point, including
points off the cycle. No periodicity of the minimizing root is assumed. -/
def BasinMin (z b : Nat) :=
  b%3≠0 ∧ Hits z b ∧ ∀ y, y%3≠0 → Hits z y → b≤y

theorem basinChecks {z b t : Nat} (p : 0<t) (r : run z t=z)
    (m : BasinMin z b) : ∀ n, Check b n := by
  apply pass.mp
  intro k y l v h
  apply m.2.2 y v
  obtain ⟨s,w⟩ := m.2.1
  by_cases a : k≤s
  · exact ⟨l+(s-k),by rw [shifted,h,← shifted,Nat.add_sub_of_le a,w]⟩
  · have hit : Hits z (run b k) := by
      rw [show k=s+(k-s) by omega,shifted,w]
      exact CycleArms.reverse p r _
    exact CycleArms.trans ⟨l,h⟩ hit

theorem basinRoot {a d i j : Nat} (ha : 1<a) (u : a%3≠0) (c : Check a d)
    (lt : i<j) (le : j≤d) (e : run a i=run a j) :
    ∃ b, BasinMin (run a i) b ∧ 1<b ∧ b≤a ∧ ¬Converges b ∧ (∀ n, Check b n) ∧
      (b=a ∨ (b<a ∧ ∀ s, run b s=run a i → d<s)) := by
  obtain ⟨b,⟨v,h⟩,m⟩ := FloorUnion.least
    (P:=fun y => y%3≠0 ∧ Hits (run a i) y) ⟨a,u,i,rfl⟩
  have root : BasinMin (run a i) b := ⟨v,h,fun _ q w => m _ ⟨q,w⟩⟩
  have l := root.2.2 a u ⟨i,rfl⟩
  have checks := basinChecks (by omega : 0<j-i) (periodic lt e) root
  have nc : ¬Converges b := by
    rintro ⟨n,g⟩
    obtain ⟨k,w⟩ := h
    by_cases s : k≤n
    · apply nonconverges ha c lt le e
      exact ⟨i+(n-k),by rw [shifted,← w,← shifted,Nat.add_sub_of_le s,g]⟩
    · have back : Hits 1 (run b k) := by
        rw [show k=n+(k-n) by omega,shifted,g]
        exact CycleArms.reverse (by decide : 0<2) (by decide : run 1 2=1) _
      rw [w] at back
      exact nonconverges ha c lt le e (CycleArms.trans ⟨i,rfl⟩ back)
  have gt : 1<b := by
    have ne : b≠1 := fun g => nc ⟨0,g⟩
    omega
  refine ⟨b,root,gt,l,nc,checks,?_⟩
  by_cases z : b=a
  · exact .inl z
  · exact .inr ⟨by omega,fun s w => Nat.lt_of_not_ge fun y =>
      c b (by omega) v s y i (by omega) w⟩

/-- For the cycle minimum, either it equals the least unit predecessor
or that predecessor collides with it. If the start never returns, only
the second case is possible, since the start lies below the cycle. -/
theorem cycleMinimum {a d i j : Nat} (ha : 1<a) (u : a%3≠0) (c : Check a d)
    (lt : i<j) (le : j≤d) (e : run a i=run a j) :
    ∃ z b, Hits z (run a i) ∧ (∀ x, Hits x (run a i) → z≤x) ∧
      run z (j-i)=z ∧ a≤z ∧ BasinMin (run a i) b ∧ b≤a ∧ (∀ n, Check b n) ∧
      ((b=z ∧ ∀ n, Check z n) ∨ (b<z ∧ Collision z)) ∧
      (LastOdd.Free a → a<z) := by
  obtain ⟨z,hit,m⟩ := FloorUnion.least
    (P:=fun x => Hits x (run a i)) ⟨run a i,0,rfl⟩
  obtain ⟨b,h,_,l,_,checks,_⟩ := basinRoot ha u c lt le e
  obtain ⟨s,w⟩ := hit
  have runz : run a (i+s)=z := by rw [shifted,w]
  have low := lower u c lt le e (i+s)
  rw [runz] at low
  have ret : run z (j-i)=z := by
    rw [← w,← shifted,Nat.add_comm s,shifted,periodic lt e]
  refine ⟨z,b,⟨s,w⟩,m,ret,low,h,l,checks,?_,?_⟩
  · by_cases same : b=z
    · exact .inl ⟨same,same ▸ checks⟩
    obtain ⟨k,q⟩ := CycleArms.trans h.2.1 (show Hits z (run a i) from ⟨s,w⟩)
    exact .inr ⟨by omega,b,k,0,by omega,h.1,q⟩
  · intro f
    exact Nat.lt_of_le_of_ne low fun aeq => f (j-i) (by omega) (aeq.symm ▸ ret)

end GuardRepeat
