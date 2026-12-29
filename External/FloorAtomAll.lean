import FloorParents
import FloorAtom
import BalanceLanding

/-! Large predecessors force positive atoms at every permanent unit minimum.
Even when y is on a cycle, all returnable values on its orbit lie below
the maximum of a finite prefix. -/
namespace FloorAtomAll
open Finset GateTest FloorRoot FloorClock Q3ShellCount CrossScale Filter Clock24
open FloorAtom
variable {h x z y i : ℕ}

theorem cycleBound (y : ℕ) : ∃ M, ∀ j : ℕ, Hits y (run y j) → run y j ≤ M := by
  by_cases r : ∃ s : ℕ, 0<s ∧ run y s=y
  · obtain ⟨s,p,t⟩ := r
    refine ⟨(range s).sup (run y),fun j hj => ?_⟩
    clear hj
    induction j using Nat.strong_induction_on with
    | h j ih =>
      by_cases a : j<s
      · exact le_sup (f:=run y) (mem_range.mpr a)
      have m := ih (j-s) (by omega)
      rw [show j=s+(j-s) by omega,shifted,t]
      exact m
  refine ⟨y,?_⟩
  rintro j ⟨i,e⟩
  by_cases s : j=0
  · simp [s,run]
  exact False.elim (r ⟨j+i,by omega,by rwa [shifted]⟩)

theorem pathBound (x y : ℕ) : ∃ M, ∀ j : ℕ, Hits y (run x j) → run x j ≤ M := by
  obtain ⟨M,a⟩ := cycleBound y
  by_cases r : Hits y x
  · obtain ⟨s,t⟩ := r
    refine ⟨max M ((range s).sup (run x)),fun j => ?_⟩
    by_cases p : j<s
    · exact fun _ => le_max_of_le_right (le_sup (f:=run x) (mem_range.mpr p))
    rw [show j=s+(j-s) by omega,shifted,t]
    exact fun e => le_max_of_le_left (a _ e)
  refine ⟨0,?_⟩
  rintro j ⟨i,e⟩
  exact False.elim (r ⟨j+i,by rwa [shifted]⟩)

theorem threshold (y : ℕ) :
    ∃ M, ∀ z > M, Hits y z → ∀ x < y, ¬ Hits z x := by
  choose f g using fun x => pathBound x y
  refine ⟨(range y).sup f,?_⟩
  rintro z l h x p ⟨j,e⟩
  apply l.not_ge
  rw [←e] at h ⊢
  exact (g x j h).trans (le_sup (f:=f) (mem_range.mpr p))

theorem tagged {j : ℕ} (v : ∀ x < y, ¬Hits z x)
    (e : run z j=y) (t : ∀ i < j, y ≤ run z i) (d : ∀ i, y ≤ run y i)
    (m : x ∈ box h) (b : Hits z x)
    (u : x ∉ TimedMinimum.unresolved (2^h)) : label h x=y := by
  obtain ⟨s,q⟩ := b
  have r : x ∈ Ico (2^h) (2*2^h) := by simpa [box,pow_succ'] using m
  obtain ⟨i,ti,w⟩ := (TimedMinimum.allThresholds r u y).mp
    ⟨s+j,by rw [shifted,q,e]⟩
  rw [clock] at ti
  apply le_antisymm
  · exact (inf'_le (run x) (mem_range.mpr (Nat.lt_succ_of_le ti))).trans w
  apply le_inf'
  intro k _
  by_cases l : k<s
  · exact le_of_not_gt (fun g => v _ g ⟨s-k,by rw [←shifted,Nat.add_sub_of_le l.le,q]⟩)
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt l)
  rw [shifted,q]
  by_cases g : r<j
  · exact t _ g
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt g)
  rw [shifted,e]
  exact d _

theorem fromWitness {j : ℕ} (o : z%2=1) (b : z%3≠0) (v : ∀ x < y, ¬Hits z x)
    (e : run z j=y) (t : ∀ i < j, y ≤ run z i) (d : ∀ i, y ≤ run y i) :
    ∃ c L : ℕ, ∀ h ≥ L, 2^h ≤ c*(atom h y).card := by
  classical
  obtain ⟨c,K,q⟩ := FloorRootDensity.shell z o b
  obtain ⟨J,l⟩ := eventually_atTop.mp (TimedMinimum.small (2*c))
  refine ⟨2*c,K+J,?_⟩
  intro h hh
  have p := Nat.lt_two_pow_self (n:=h)
  have r := q _ (by omega : K≤2^h)
  change 2^h ≤ c*PrimitiveRoots.tally (fun i => Hits z (2^h+i)) (2^h) at r
  rw [FloorZeroOne.tally_card (Hits z)] at r
  have s : (box h).filter (Hits z) ⊆ atom h y ∪ TimedMinimum.unresolved (2^h) := by
    intro x hx
    obtain ⟨m,g⟩ := mem_filter.mp hx
    by_cases n : x ∈ TimedMinimum.unresolved (2^h)
    · exact mem_union.mpr (.inr n)
    exact mem_union.mpr (.inl (mem_filter.mpr ⟨m,tagged v e t d m g n⟩))
  have a := r.trans (Nat.mul_le_mul_left c ((card_le_card s).trans (card_union_le ..)))
  rw [Nat.mul_add] at a
  have w := l _ (by omega : J≤2^h)
  rw [Nat.mul_assoc] at w ⊢
  omega

theorem persistent (p : y%2=1) (q : y%3≠0) (d : ∀ i, y ≤ run y i) :
    ∃ c L : ℕ, ∀ h ≥ L, 2^h ≤ c*(atom h y).card := by
  obtain ⟨M,w⟩ := threshold y
  obtain ⟨z,⟨l,o,b,a,_,e⟩,v⟩ := FloorParents.unbounded p q M
  have g : 2^(a+1)*y=3*z+1 := by
    rw [pow_succ',mul_assoc,←e,T,if_neg (by omega)]
    omega
  have r := Competition.WordClock.pathClock (show Competition.WordClock.Path z [a+1] y from
    .cons o (Nat.succ_pos a) g (.nil _))
  have h : run z (a+1)=y := by simpa using r.1
  exact fromWitness o b (w z v ⟨_,h⟩) h
    (fun i hi => BalanceLanding.block o g l.le (by omega) hi) d

#print axioms threshold
#print axioms fromWitness
#print axioms persistent

theorem attained (e : label h x=y) : Hits y x := by
  obtain ⟨i,_,w⟩ := exists_mem_eq_inf' (show (range (limit h+1)).Nonempty by simp) (run x)
  exact ⟨i,w.symm.trans e⟩

theorem multiples (d : y%3=0) (h : ℕ) : (atom h y).card ≤ y+1 := by
  apply le_trans _ (small_card h (y+1))
  apply card_le_card
  intro x hx
  obtain ⟨m,e⟩ := mem_filter.mp hx
  obtain ⟨i,w⟩ := attained e
  exact mem_filter.mpr ⟨m,Nat.lt_succ_of_le ((exceptional (j:=i) (x:=x)
    (by rwa [w])).trans w.le)⟩

theorem falls (e : run y i < y) (h : ℕ) : atom h y ⊆ TimedMinimum.unresolved (2^h) := by
  classical
  intro x hx
  obtain ⟨m,t⟩ := mem_filter.mp hx
  obtain ⟨j,w⟩ := attained t
  refine mem_filter.mpr ⟨by simpa [box,pow_succ'] using m,?_⟩
  rintro ⟨n,l,g⟩
  rw [clock] at l
  have p : label h x ≤ run x n := inf'_le _ (mem_range.mpr (Nat.lt_succ_of_le l))
  have q := g (j+i)
  rw [shifted,w] at q
  omega

theorem classify (y : ℕ) :
    (∃ c L : ℕ, ∀ h ≥ L, 2^h ≤ c*(atom h y).card) ↔
      y%2=1 ∧ y%3≠0 ∧ ∀ i, y≤run y i := by
  refine ⟨?_,fun ⟨o,u,p⟩ => persistent o u p⟩
  rintro ⟨c,L,v⟩
  have u : y%3≠0 := by
    intro w
    let h := L+c*(y+1)
    have t := (v h (by unfold h;omega)).trans (Nat.mul_le_mul_left _ (multiples w h))
    have := Nat.lt_two_pow_self (n:=h)
    unfold h at *
    omega
  have d (i) : y≤run y i := by
    by_contra! p
    obtain ⟨K,g⟩ := eventually_atTop.mp (TimedMinimum.small c)
    let h := K+L
    have t := Nat.lt_two_pow_self (n:=h)
    have f := g (2^h) (by unfold h at *;omega)
    exact f.not_ge ((v h (by unfold h;omega)).trans (Nat.mul_le_mul_left _ (card_le_card (falls p h))))
  have e : y≤T y := d 1
  unfold T at e
  exact ⟨by split at e <;> omega,u,d⟩

#print axioms multiples
#print axioms falls
#print axioms classify
end FloorAtomAll
