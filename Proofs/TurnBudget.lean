import OrbitTurn

namespace TurnBudget
open OrbitTurn OrbitWindows GateTest PrimitiveRoots FloorUnion Classical WordCover OddCharge

structure Net (N q R : Nat) where
  pos : 0<q
  path : Nat → Nat → Nat
  start : ∀ x<N, path 0 x=N+x
  inside : ∀ i<q, ∀ x<N, N≤path i x ∧ path i x<2*N
  step : ∀ i, i+1<q → ∀ x<N, Link (path i x) (path (i+1) x)
  thin : ∀ i<q, ∀ y, tally (fun x => path i x=y) N ≤ 6
  mesh : ∀ x<N, ∀ y<N, R≤y → y+R<N → ∃ i<q, path i x≤N+y+R ∧ N+y≤path i x+R

noncomputable def B (N : Nat) := tally (fun t => N≤t ∧ Boundary t) (8*N)

private theorem flat (n : Nat) : tally (fun _ => True) n=n := by
  unfold tally
  induction n with
  | zero => rfl
  | succ n ih => rw [bill,ih];simp [bit]

theorem faultCover {N q R : Nat} (net : Net N q R) (big : 2≤N)
    (h : ∀ x<N, Converges (N+x) → ∃ i<q, Fault N (net.path i x)) :
    tally (fun x => Converges (N+x)) N ≤ 6*q*(6*B N+3) := by
  have a : tally (fun x => Converges (N+x)) N ≤
      6*tally (Fault N) (2*N)*tally (fun _ => True) q := by
    apply sumCover _ _ (fun i x => Fault N (net.path i x))
    · intro x l p
      obtain ⟨i,b,v⟩ := h x l p
      exact ⟨i,b,trivial,v⟩
    · intro i b _
      apply sumCover _ _ (fun y x => net.path i x=y)
      · exact fun x l p => ⟨_,(net.inside i b x l).2,p,rfl⟩
      · exact fun y _ _ => net.thin i b y
  rw [flat,Nat.mul_right_comm] at a
  exact Nat.le_trans a (Nat.mul_le_mul_left _ (OrbitTurn.cost N big))

private def mark (N t : Nat) := (N≤t ∧ Change t) ∨ t=N ∨ t=2*N

private theorem marks (N : Nat) : tally (mark N) (8*N) ≤ 2*B N+3 := by
  have a : tally (fun t => t=N ∨ t=2*N) (8*N) ≤ 2 := by
    apply cover _ (fun j t => (j=0 ∧ t=N) ∨ (j=1 ∧ t=2*N))
    · intro t _ p
      rcases p with p|p
      · exact ⟨0,by decide,.inl ⟨rfl,p⟩⟩
      · exact ⟨1,by decide,.inr ⟨rfl,p⟩⟩
    · intro j _ i _ k _ x y;omega
  have z : tally (mark N) (8*N) ≤ tally (fun t => N≤t ∧ Change t) (8*N) +
      tally (fun t => t=N ∨ t=2*N) (8*N) := by
    unfold tally
    rw [← TripleAverage.add]
    apply HubVariance.mono
    intro t _
    by_cases p : N≤t ∧ Change t <;> by_cases r : t=N ∨ t=2*N <;> simp [bit,mark,p,r]
  have := orient N (8*N)
  have : bit (Converges (8*N))≤1 := by unfold bit;split <;> omega
  unfold B
  omega

theorem changeCover {N q R x : Nat} (net : Net N q R) (big : 2≤N) (l : x<N)
    (all : ∀ i<q, Converges (net.path i x)) :
    tally (fun y => ¬Converges (N+y)) N ≤ (2*R+1)*(2*B N+3) := by
  apply Nat.le_trans _ (Nat.mul_le_mul_left _ (marks N))
  apply sumCover _ _ (fun t y => t≤N+y+R ∧ N+y≤t+R)
  · intro y hy p
    by_cases r : R≤y
    · by_cases s : y+R<N
      · obtain ⟨i,b,u,v⟩ := net.mesh x l y hy r s
        obtain ⟨g,w⟩ := net.inside i b x l
        by_cases e : net.path i x≤N+y
        · obtain ⟨t,a,d,h⟩ := crossing e (fun f => p (f.mp (all i b)))
          exact ⟨t,by omega,.inl ⟨by omega,h⟩,by omega⟩
        · obtain ⟨t,a,d,h⟩ := crossing (show N+y≤net.path i x by omega)
            (fun f => p (f.mpr (all i b)))
          exact ⟨t,by omega,.inl ⟨by omega,h⟩,by omega⟩
      · exact ⟨2*N,by omega,.inr (.inr rfl),by omega⟩
    · exact ⟨N,by omega,.inr (.inl rfl),by omega⟩
  · intro t _ _
    apply cover _ (fun j y => N+y+R=t+j)
    · intro y _ p;exact ⟨N+y+R-t,by omega,by omega⟩
    · intro j _ i _ k _ a b;omega

theorem total {N q R c : Nat} (net : Net N q R) (big : 2≤N)
    (yes : N≤c*tally (fun x => Converges (N+x)) N)
    (no : N≤c*tally (fun x => ¬Converges (N+x)) N) :
    N ≤ c*(6*q*(6*B N+3)+(2*R+1)*(2*B N+3)) := by
  by_cases h : ∀ x<N, Converges (N+x) → ∃ i<q, Fault N (net.path i x)
  · exact Nat.le_trans yes (Nat.mul_le_mul_left _ (Nat.le_trans (faultCover net big h)
      (Nat.le_add_right _ _)))
  obtain ⟨x,f⟩ := Classical.not_forall.mp h
  have hx : x<N := Nat.lt_of_not_ge fun u => f fun v => False.elim (Nat.not_lt_of_ge u v)
  have c0 : Converges (N+x) := Classical.byContradiction fun a => f fun _ b => False.elim (a b)
  have all (i : Nat) (l : i<q) : Converges (net.path i x) := by
    induction i with
    | zero => rwa [net.start x hx]
    | succ i ih =>
      apply Classical.byContradiction
      intro p
      exact f fun _ _ => ⟨i,by omega,(net.inside i (by omega) x hx).1,_,net.step i l x hx,
        fun e => p (e.mp (ih (by omega)))⟩
  exact Nat.le_trans no (Nat.mul_le_mul_left _ (Nat.le_trans (changeCover net big hx all)
    (Nat.le_add_left _ _)))

end TurnBudget
