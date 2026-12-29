-- Lean 4.30-rc2. Arbitrary low thresholds, even chosen separately per origin.
import GuardClockHigh
namespace GuardClockLow
open GuardClockExit GuardClockWall GuardClockMeter GuardArmStrip GuardArmLayers
open ExitRecord GateTest WordCover Clock24 CrossScale ChargeLanding Filter

def Bdd (u : ℕ) := ∃ b, ∀ i, run u i≤b

theorem finite {u : ℕ} (g : Converges u) : Bdd u := by
  obtain ⟨n,e⟩ := g
  obtain ⟨b,a⟩ := PairTrace.bound (fun i v => run u i=v)
    (fun i => ⟨_,fun v h => Nat.le_of_eq h.symm⟩) n
  refine ⟨b+2,fun i => ?_⟩
  by_cases h : n≤ i
  · have := ready e h;omega
  have := a i (by omega) _ rfl;omega

theorem common (R : ℕ) : ∃ B, ∀ u<R, Bdd u → ∀ i, run u i≤B := by
  induction R with
  | zero => exact ⟨0,fun u l => by omega⟩
  | succ r ih =>
    obtain ⟨b,f⟩ := ih
    have g : ∃ c, Bdd r → ∀ i, run r i≤c := by
      by_cases h : Bdd r
      · obtain ⟨c,v⟩ := h;exact ⟨c,fun _ => v⟩
      exact ⟨0,fun v => False.elim (h v)⟩
    obtain ⟨c,v⟩ := g
    refine ⟨b+c,fun u l w i => ?_⟩
    by_cases e : u=r
    · subst u;exact (v w i).trans (Nat.le_add_left _ _)
    exact (f u (by omega) w i).trans (Nat.le_add_right _ _)

theorem meeting {L A u x : ℕ} (p : matchAt L A u x) :
    ∃ a n j, A<a ∧ odds x n=A ∧ run x n=a ∧ run u j=a := by
  obtain ⟨a,j,⟨b,i,t,l,q,e⟩,g⟩ := p
  exact ⟨a,i+t,j,g.2.1.1,by rw [splitOdds,l.1,e],by rw [shifted,l.1,q.1],g.1⟩

theorem force {h x u A L : ℕ} (z : 128≤h) (l : 2^h≤x) (g : Good h x)
    (p : matchAt L A u x) : ∃ j, h<3*run u j := by
  obtain ⟨a,n,j,b,f,e,v⟩ := meeting p
  refine ⟨j,?_⟩
  rw [v]
  by_cases k : h/2<a
  · omega
  have w : h/2≤2^(h/2) := (Nat.lt_two_pow_self).le
  have c := low l g (i:=n) (L:=2^(h/2)) (by omega) le_rfl
  omega

theorem escape (R : ℕ) : ∀ᶠ h in atTop, ∀ x, 2^h≤x → Good h x →
    ∀ u<R, ∀ L A, matchAt L A u x → ¬Bdd u := by
  obtain ⟨B,f⟩ := common R
  filter_upwards [eventually_ge_atTop (3*B+128)] with h a
  intro x l p u r L A m b
  obtain ⟨j,c⟩ := force (by omega) l p m
  have := f u r b j
  omega

theorem color {L A u x : ℕ} (p : matchAt L A u x) :
    Converges u ↔ Converges x := by
  obtain ⟨a,n,j,_,_,b,c⟩ := meeting p
  unfold Converges
  rw [reach u j,reach x n,b,c]

theorem obstruction (R : ℕ) : ∀ᶠ h in atTop, ∀ T L x, remain T L h x →
    (∀ u<R, ∀ B A, ¬matchAt B A u x) ∧
    (∀ u<R, ∀ B A, matchAt B A u (x+1) → ¬Bdd u ∧ ¬GateTest.Converges (x+1)) := by
  filter_upwards [escape R] with h e
  rintro T L x ⟨⟨l,w⟩,p,q⟩
  have v : Converges x := by
    obtain ⟨n,_,a⟩ := (ends w ((Nat.two_pow_pos _).trans_le l)).1
    exact ⟨_,a.1⟩
  constructor
  · intro u r B A m
    exact e x l p u r B A m (finite ((color m).mpr v))
  intro u r B A m
  have f := e _ (l.trans (Nat.le_succ _)) q u r B A m
  exact ⟨f,fun c => f (finite ((color m).mpr c))⟩

#print axioms escape
#print axioms obstruction
end GuardClockLow
