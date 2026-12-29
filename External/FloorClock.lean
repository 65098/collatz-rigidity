import TimedMinimum
import FloorForce

/-! Completely finite, integer-only tests at dyadic shortcut deadlines. -/
namespace FloorClock
open Finset CrossScale GateTest Q3ShellCount Filter Topology
variable {d : ℕ → ℕ}

def misses (h D : ℕ) := (box h).filter fun b => 1 ∉ (range (D+1)).image (run b)

def Test (d : ℕ → ℕ) : Prop := ∀ C K : ℕ, ∃ h ≥ K, C*(misses h (d h)).card < 2^h

theorem obstruction (a : ∃ x, 0<x ∧ ¬Converges x) :
    ∃ C K : ℕ, ∀ h ≥ K, ∀ D : ℕ, 2^h ≤ C*(misses h D).card := by
  obtain ⟨C,K,t⟩ := CollatzDensity.shellDensity a
  refine ⟨C,K,?_⟩
  intro h hh D
  have m : FloorForce.bad h ⊆ misses h D := by
    classical
    intro b hb
    obtain ⟨r,e⟩ := mem_filter.mp hb
    apply mem_filter.mpr
    refine ⟨r,?_⟩
    intro u
    obtain ⟨i,_,f⟩ := mem_image.mp u
    exact e ⟨i,f⟩
  apply le_trans _ (Nat.mul_le_mul_left C (card_le_card m))
  rw [FloorForce.size]
  exact t _ (hh.trans Nat.lt_two_pow_self.le)

theorem sufficient (t : Test d) : ∀ x, 0<x → Converges x := by
  intro x p
  by_contra n
  obtain ⟨C,K,u⟩ := obstruction ⟨x,p,n⟩
  obtain ⟨h,a,b⟩ := t C K
  exact b.not_ge (u h a _)

def limit (h : ℕ) := 97*(h+2)/20

theorem clock (h : ℕ) : TimedClock.limit (2^h) = limit h := by
  have a : (2^h:ℕ).log2 = h := by
    rw [Nat.log2_eq_log_two,Nat.log_pow (by decide : 1<2)]
  rw [TimedClock.limit,TimedClock.bits,a,limit]

theorem transfer (g : ∀ x, 0<x → Converges x) {h D : ℕ} (l : limit h ≤ D) :
    misses h D ⊆ TimedMinimum.unresolved (2^h) := by
  classical
  intro b hb
  obtain ⟨u,v⟩ := mem_filter.mp hb
  apply mem_filter.mpr
  refine ⟨by simpa [box,pow_succ'] using u,?_⟩
  rintro ⟨i,t,w⟩
  rw [clock] at t
  have p := (Nat.two_pow_pos _).trans_le (mem_Ico.mp u).1
  obtain ⟨j,e⟩ := g b p
  exact v (mem_image.mpr ⟨i,mem_range.mpr (Nat.lt_succ_of_le (t.trans l)),
    le_antisymm ((w j).trans e.le) (GateTest.pos b i p)⟩)

theorem fast (g : ∀ x, 0<x → Converges x) (C : ℕ) :
    ∀ᶠ h : ℕ in atTop, ∀ D ≥ limit h, C*(misses h D).card < 2^h := by
  obtain ⟨K,u⟩ := eventually_atTop.mp (TimedMinimum.small C)
  filter_upwards [eventually_ge_atTop K] with h a
  intro D t
  exact lt_of_le_of_lt (Nat.mul_le_mul_left C (card_le_card (transfer g t)))
    (u _ (a.trans Nat.lt_two_pow_self.le))

theorem equivalence (s : ∀ᶠ h in atTop, limit h ≤ d h) :
    Test d ↔ ∀ x, 0<x → Converges x := by
  refine ⟨sufficient,?_⟩
  intro g C K
  obtain ⟨h,t,q,l⟩ := ((eventually_ge_atTop K).and ((fast g C).and s)).exists
  exact ⟨h,t,q _ l⟩

theorem criterion :
    (∀ C K : ℕ, ∃ h ≥ K, C*(misses h (97*(h+2)/20)).card < 2^h) ↔
      ∀ x, 0<x → Converges x :=
  equivalence (d:=limit) (Eventually.of_forall fun _ => le_rfl)

theorem eleven : Test (fun h => 11*h) ↔ ∀ x, 0<x → Converges x := by
  apply equivalence
  filter_upwards [eventually_ge_atTop (2:ℕ)] with h hh
  unfold limit
  omega

#print axioms criterion
#print axioms eleven
end FloorClock
