import FullWindow
import C2Cut
import B2Twin
import FourIntent

namespace EndToEnd
open Filter GateTest GuardArmStrip StripMinimum IntentAudit CrossScale

def Standard : Prop := ∀ x : ℕ, 0<x → ∃ n, TriplePath.orbit x n = 1

theorem convert : Standard ↔ ∀ x, 0<x → Converges x := by
  change (∀ x : ℕ, 0<x → TriplePath.hits x) ↔ _
  simp only [CollatzResearch.ordinary_iff_shortcut]

theorem localClear (g : Standard) (T N : ℕ) :
    ∀ᶠ L in atTop, ∀ x : ℕ, 0<x → x≤N → ¬Strip T L x := by
  induction N with
  | zero => exact Eventually.of_forall fun _ _ _ _ => by omega
  | succ n ih =>
    filter_upwards [ih,point (t:=T) (Nat.succ_pos n)] with L h p
    intro x a b
    rcases eq_or_lt_of_le b with rfl|l
    · exact fun s => (p.mp s).2 (convert.mp g _ (Nat.succ_pos _))
    · exact h x a (by omega)

theorem cofinal (N : ℕ → ℕ) (u : Tendsto N atTop atTop) :
    Standard ↔ ∃ᶠ T in atTop, ∃ L, ∀ x : ℕ, 0<x → x≤N T → ¬Strip T L x := by
  refine ⟨fun g => Frequently.of_forall fun T => (localClear g T (N T)).exists,?_⟩
  intro h
  apply convert.mpr
  intro x p
  induction x with
  | zero => omega
  | succ y ih =>
    by_cases z : y=0
    · subst y; exact ⟨0,rfl⟩
    have a : 0<y := Nat.pos_of_ne_zero z
    obtain ⟨n,e⟩ := ih a
    by_contra bad
    apply h
    filter_upwards [eventually_ge_atTop n,u.eventually (eventually_ge_atTop y)] with T t l
    rintro ⟨L,w⟩
    exact w y a l (survives_all a ⟨stays a t (by omega),bad⟩ L)

theorem combine (J B : ℕ → ℕ) (j : Tendsto J atTop atTop) (b : Tendsto B atTop atTop)
    (K : ℕ → ℕ → ℕ → ℕ) {A : ℕ → ℕ} (v : IslandPortIterLog.Valid A) :
    (∃ C : ℝ, ∃ᶠ T in atTop, ∃ L, C2Cut.cut T L (B T) (J T) ≤ C) ↔
    (∀ H, ForestTwinCost.cost K A H = 0) := by
  rw [← C2Cut.criterion J B j b]
  exact ⟨fun g => B2Twin.vanishes g K A, fun h => (B2Twin.bounded_iff K v).mp
    ⟨0, Frequently.of_forall fun H => le_of_eq (h H)⟩⟩

#print axioms convert
#print axioms localClear
#print axioms cofinal
#print axioms combine
end EndToEnd
