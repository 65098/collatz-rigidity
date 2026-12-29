import CapSide
import WordCover
import FloorRootDensity
import FloorZeroOne
import PeriodSources

/-! A fixed positive atom of the finite minimum in every sufficiently high
shell under nonconvergence, allowing the exceptional initial even descent. -/
namespace FloorAtom
open Finset Q1Retention GateTest FloorRoot FloorClock Q3ShellCount CrossScale Filter
variable {h y x j : ℕ}

def label (h x : ℕ) : ℕ := (range (limit h+1)).inf' (by simp) (run x)
def atom (h y : ℕ) := (box h).filter fun x => label h x=y

def candidate (y : ℕ) := 0<y ∧ y%3≠0 ∧ ¬Converges y
def least (y : ℕ) := candidate y ∧ ∀ x, candidate x → y≤x

theorem seed (a : ¬∀ x, 0<x → Converges x) : ∃ y, least y := by
  apply FloorUnion.least
  push Not at a
  obtain ⟨x,p,r⟩ := a
  obtain ⟨u,o,d,e⟩ := description x p
  obtain ⟨t,_,g⟩ := Q1Retention.reach _ u 1
  change run (oddPart x) t=S (oddPart x) at g
  refine ⟨S (oddPart x),orbitPos _ u 1,fun f => CapSide.unit o (Nat.dvd_of_mod_eq_zero f),?_⟩
  rintro ⟨i,b⟩
  exact r ⟨d+(t+i),by rw [Clock24.shifted,e,Clock24.shifted,g,b]⟩

theorem properties (a : least y) : 1<y ∧ y%2=1 := by
  obtain ⟨⟨p,u,r⟩,q⟩ := a
  have v : y≠1 := fun h => r ⟨0,h⟩
  refine ⟨by omega,?_⟩
  have w : y ≤ run y 1 := q _ ⟨GateTest.pos _ _ p,GateTest.unit _ _ u,
    fun g => r ((WordCover.reach _ _).mpr g)⟩
  change y≤T y at w
  unfold T at w
  split at w <;> omega

theorem exceptional (d : run x j % 3=0) : oddPart x ≤ run x j := by
  induction j generalizing x with
  | zero => exact (PeriodSpine.strip 0 x).2
  | succ i ih =>
    rw [add_comm,Clock24.shifted] at d ⊢
    have q := ih d
    have p : x%2=0 := by
      by_contra b
      apply GateTest.unit _ i (show run x 1%3≠0 from by
        change T x%3≠0
        rw [T,if_neg b];omega) d
    have e : x=2*run x 1 := by change x=2*T x; rw [T,if_pos p];omega
    exact ((congrArg oddPart e).trans (ev _)).le.trans q

theorem inj (h : ℕ) : Set.InjOn oddPart (box h : Set ℕ) := by
  intro a ha b hb e
  obtain ⟨i,p⟩ := PeriodSources.power a
  obtain ⟨j,q⟩ := PeriodSources.power b
  rw [e] at p
  have u := mem_Ico.mp (show a ∈ box h from ha)
  have v := mem_Ico.mp (show b ∈ box h from hb)
  rw [pow_succ] at u v
  rcases lt_trichotomy i j with r|r|r
  · have g := Nat.mul_le_mul_right (oddPart b) (Nat.pow_le_pow_right (by decide : 0<2) (show i+1≤j from r))
    rw [pow_succ',mul_assoc,←p,←q] at g
    omega
  · rw [p,r,←q]
  have g := Nat.mul_le_mul_right (oddPart b) (Nat.pow_le_pow_right (by decide : 0<2) (show j+1≤ i from r))
  rw [pow_succ',mul_assoc,←q,←p] at g
  omega

def small (h y : ℕ) := (box h).filter fun x => oddPart x < y

theorem small_card (h y : ℕ) : (small h y).card ≤ y := by
  have s : (small h y).image oddPart ⊆ range y :=
    image_subset_iff.mpr fun x hx => mem_range.mpr (mem_filter.mp hx).2
  have g := card_le_card s
  rwa [card_image_of_injOn (s:=small h y) (fun _ ha _ hb => inj h (mem_filter.mp ha).1 (mem_filter.mp hb).1),
    card_range] at g

theorem tagged (a : least y) (m : x ∈ box h) (b : Hits y x) (e : y ≤ oddPart x)
    (u : x ∉ TimedMinimum.unresolved (2^h)) : label h x=y := by
  classical
  have p : 0<x := (Nat.two_pow_pos _).trans_le (mem_Ico.mp m).1
  obtain ⟨t,w⟩ := b
  have r : ¬Converges x := by
    intro g
    have z := (WordCover.reach x t).mp g
    rw [w] at z
    exact a.1.2.2 z
  have q : x ∈ Ico (2^h) (2*2^h) := by simpa [box,pow_succ'] using m
  obtain ⟨j,tj,v⟩ := (TimedMinimum.allThresholds q u y).mp ⟨t,w.le⟩
  rw [clock] at tj
  apply le_antisymm
  · exact (inf'_le (run x) (mem_range.mpr (Nat.lt_succ_of_le tj))).trans v
  apply le_inf'
  intro i _
  by_cases f : run x i %3=0
  · exact e.trans (exceptional f)
  exact a.2 _ ⟨GateTest.pos _ _ p,f,fun z => r ((WordCover.reach x i).mpr z)⟩

theorem count (a : least y) (h : ℕ) :
    FoldShell.sum (indicator y) (2^h) (2^h) ≤
      (atom h y).card + y + (TimedMinimum.unresolved (2^h)).card := by
  classical
  change PrimitiveRoots.tally (fun i => Hits y (2^h+i)) (2^h) ≤ _
  rw [FloorZeroOne.tally_card (Hits y)]
  have sub : (box h).filter (Hits y) ⊆
      atom h y ∪ small h y ∪ TimedMinimum.unresolved (2^h) := by
    intro x hx
    obtain ⟨m,b⟩ := mem_filter.mp hx
    by_cases n : x ∈ TimedMinimum.unresolved (2^h)
    · exact mem_union.mpr (.inr n)
    apply mem_union.mpr ∘ Or.inl ∘ mem_union.mpr
    by_cases q : oddPart x < y
    · exact .inr (mem_filter.mpr ⟨m,q⟩)
    exact .inl (mem_filter.mpr ⟨m,tagged a m b (le_of_not_gt q) n⟩)
  exact (card_le_card sub).trans ((card_union_le ..).trans
    (Nat.add_le_add_right ((card_union_le ..).trans (Nat.add_le_add_left (small_card h y) _)) _))

theorem persistent (a : least y) :
    ∃ c L : ℕ, ∀ h ≥ L, 2^h ≤ c*(atom h y).card := by
  obtain ⟨c,K,t⟩ := FloorRootDensity.shell y (properties a).2 a.1.2.1
  obtain ⟨J,v⟩ := eventually_atTop.mp (TimedMinimum.small (3*c))
  refine ⟨3*c,K+J+3*c*y,?_⟩
  intro h hh
  have b := Nat.lt_two_pow_self (n:=h)
  have m := (t _ (by omega : K≤2^h)).trans (Nat.mul_le_mul_left _ (count a h))
  rw [Nat.mul_add,Nat.mul_add] at m
  have w := v _ (by omega : J≤2^h)
  rw [Nat.mul_assoc] at w ⊢
  rw [Nat.mul_assoc 3 c y] at hh
  omega

theorem obstruction (a : ¬∀ x, 0<x → Converges x) :
    ∃ y > 1, y%2=1 ∧ y%3≠0 ∧ ¬Converges y ∧
      ∃ c L : ℕ, ∀ h ≥ L, 2^h ≤ c*(atom h y).card := by
  obtain ⟨y,g⟩ := seed a
  exact ⟨y,(properties g).1,(properties g).2,g.1.2.1,g.1.2.2,persistent g⟩

theorem rare (a : ∀ x, 0<x → Converges x) (c : ℕ) :
    ∀ᶠ h : ℕ in atTop, ∀ y > 1, c*(atom h y).card < 2^h := by
  classical
  filter_upwards [FloorGap.uniform c] with h g
  intro y p
  have sub : atom h y ⊆ misses h (limit h) := by
    intro x hx
    obtain ⟨m,v⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨m,?_⟩
    intro e
    obtain ⟨i,u,t⟩ := mem_image.mp e
    have s : label h x ≤ run x i := inf'_le _ u
    omega
  have z : FloorForce.bad h=∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨m,r⟩ := mem_filter.mp hx
    exact r (a x ((Nat.two_pow_pos _).trans_le (mem_Ico.mp m).1))
  have w := (g _ le_rfl).2
  rw [z,card_empty,Nat.sub_zero] at w
  exact (Nat.mul_le_mul_left _ (card_le_card sub)).trans_lt w

theorem criterion :
    (∀ y > 1, ∀ c L : ℕ, ∃ h ≥ L, c*(atom h y).card < 2^h) ↔
      ∀ x, 0<x → Converges x := by
  constructor
  · intro t
    by_contra n
    obtain ⟨y,p,_,_,_,c,L,u⟩ := obstruction n
    obtain ⟨h,l,b⟩ := t y p c L
    exact b.not_ge (u h l)
  intro a y p c L
  obtain ⟨h,l,g⟩ := ((eventually_ge_atTop L).and (rare a c)).exists
  exact ⟨h,l,g y p⟩

#print axioms small_card
#print axioms tagged
#print axioms obstruction
#print axioms rare
#print axioms criterion

theorem unitCriterion :
    (∀ y > 1, y%2=1 → y%3≠0 → ∀ c L : ℕ, ∃ h ≥ L, c*(atom h y).card < 2^h) ↔
      ∀ x, 0<x → Converges x := by
  constructor
  · intro t
    by_contra n
    obtain ⟨y,p,o,u,_,c,L,v⟩ := obstruction n
    obtain ⟨h,l,b⟩ := t y p o u c L
    exact b.not_ge (v h l)
  exact fun g y p _ _ => criterion.mpr g y p

#print axioms unitCriterion
end FloorAtom
