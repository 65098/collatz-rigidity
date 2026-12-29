import CutCollision
namespace GateTest
open CrossScale Clock24 LandingLift CutCollision

def Converges (x : Nat) := ∃ i, run x i=1
def Live (B : Nat) := ∃ x y, Fresh B x y
def Test := ∀ B, (B+1)%4=3 → (B+1)%3≠0 → Live B

theorem pos (x i : Nat) (h : 0<x) : 0<run x i := by
  induction i with
  | zero => exact h
  | succ i ih => rw [run];unfold T;split <;> omega

theorem unit (x i : Nat) (h : x%3≠0) : run x i%3≠0 := by
  induction i with
  | zero => exact h
  | succ i ih => rw [run];unfold T;split <;> omega

theorem live_iff (B : Nat) : Live B ↔ Drops (B+1) := by
  constructor
  · rintro ⟨x,y,f⟩
    obtain ⟨a,h|h⟩ := (classify _ _ _).mp f <;> exact (descent _).mpr ⟨a,h.2.2⟩
  intro d
  obtain ⟨a,g⟩ := (descent B).mp d
  have := bounds g
  exact ⟨B+1,a,(classify _ _ _).mpr ⟨a,Or.inl ⟨start (by omega),start (by omega),g⟩⟩⟩

theorem easy (x : Nat) (p : 1<x) (h : x%4≠3) : Drops x := by
  by_cases b : x%2=0
  · refine ⟨1,?_⟩
    rw [run,run];unfold T;split <;> omega
  refine ⟨2,?_⟩
  have a : T x=(3*x+1)/2 := by simp [T,b]
  rw [run,run,run,a];unfold T;split <;> omega

theorem forUnit (g : Test) (x : Nat) (p : 0<x) (u : x%3≠0) : Converges x := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases a : x=1
    · exact ⟨0,a⟩
    have d : Drops x := by
      by_cases b : x%4=3
      · have e := (live_iff (x-1)).mp (g _ (by omega) (by omega))
        rwa [show x-1+1=x by omega] at e
      exact easy x (by omega) b
    obtain ⟨i,l⟩ := d
    obtain ⟨j,e⟩ := ih _ l (pos x i p) (unit x i u)
    exact ⟨i+j,by rw [shifted,e]⟩

theorem equivalent : Test ↔ ∀ x, 0<x → Converges x := by
  constructor
  · intro g x p
    induction x using Nat.strongRecOn with
    | ind x ih =>
      by_cases h : x%2=0
      · have l : T x<x := by unfold T; split <;> omega
        obtain ⟨i,e⟩ := ih (T x) l (pos x 1 p)
        exact ⟨1+i,by rw [shifted];exact e⟩
      have u : T x%3≠0 := by unfold T;split <;> omega
      obtain ⟨i,e⟩ := forUnit g (T x) (pos x 1 p) u
      exact ⟨1+i,by rw [shifted];exact e⟩
  intro g B h _
  obtain ⟨i,e⟩ := g (B+1) (by omega)
  exact (live_iff B).mpr ⟨i,by omega⟩

theorem commonMin (x y : Nat) :
    (∃ B, Same B x y) ↔ ∃ a, (∃ i, run x i=a) ∧ (∃ j, run y j=a) ∧
      ∀ i, a≤run x i ∧ a≤run y i := by
  constructor
  · rintro ⟨B,b,⟨i,e,p,h⟩,⟨j,f,q,g⟩⟩
    have mn : ∀ n, (∃ s, run b s=n) → ∃ t, ∀ u, run b t ≤ run b u := by
      intro n
      induction n using Nat.strongRecOn with
      | ind n ih =>
        rintro ⟨s,a⟩
        by_cases z : ∃ u, run b u<n
        · obtain ⟨u,v⟩ := z
          exact ih _ v ⟨u,rfl⟩
        exact ⟨s,fun l => by rw [a];exact Nat.le_of_not_gt (fun w => z ⟨l,w⟩)⟩
    obtain ⟨t,v⟩ := mn b ⟨0,rfl⟩
    have lb (z r : Nat) (a : run z r=b) (w : ∀ u<r,B<run z u) (u : Nat) : run b t≤run z u := by
      by_cases k : u<r
      · have o : run b t ≤ b := v 0
        have := w u k
        omega
      rw [show u=r+(u-r) by omega,shifted,a]
      exact v _
    exact ⟨_,⟨i+t,by rw [shifted,e]⟩,⟨j+t,by rw [shifted,f]⟩,fun u => ⟨lb x i e h u,lb y j f g u⟩⟩
  rintro ⟨a,⟨i,e⟩,⟨j,g⟩,p⟩
  have aux (z : Nat) (h : ∀ t,a≤run z t) (s : Nat) (v : run z s=a) : Hits a z a := by
    induction s using Nat.strongRecOn with
    | ind s ih =>
      by_cases l : ∃ t<s,run z t=a
      · obtain ⟨t,w,f⟩ := l;exact ih t w f
      exact ⟨s,v,by omega,fun t b => Nat.lt_of_le_of_ne (h t) (fun m => l ⟨t,b,m.symm⟩)⟩
  exact ⟨a,a,aux x (fun t => (p t).1) i e,aux y (fun t => (p t).2) j g⟩
#print axioms equivalent
#print axioms commonMin
end GateTest
