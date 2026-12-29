-- Lean 4.30.0-rc2. Group the real source mass before choosing any endpoint scale.
import GuardMatchCapacity
namespace GuardMatchRows
open StripClockCost GuardRunStack GuardMatchPower GuardMatchCapacity
open GuardClockReuse GateTest Filter ScaleMatching ScaleFloor IslandPortUnique
open IslandLadderLog Classical
noncomputable section

def rows (j : ℕ) := Finset.Ico (2^j) (2^(j+1))
def live (j : ℕ) := ∑ h ∈ rows j, rate keep h
def W (j : ℕ) := (j+1)^2*((j+1).sqrt+1)

theorem logEq {h j : ℕ} (r : h∈rows j) : h.log2=j := by
  have u := Finset.mem_Ico.mp r
  exact (Nat.log2_eq_iff ((Nat.two_pow_pos j).trans_le u.1).ne').mpr u

theorem diverges (bad : ∃ x, 0<x ∧ ¬Converges x) : ¬Summable live := by
  intro y
  have e (j : ℕ) : ∑ h ∈ Finset.range (2^j), rate keep h =
      rate keep 0 + ∑ i ∈ Finset.range j, live i := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Finset.sum_range_succ,← add_assoc,← ih]
      unfold live rows
      rw [Finset.sum_Ico_eq_sub _ (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))]
      ring
  have v : Summable (rate keep) := by
    apply summable_of_sum_range_le (c:=rate keep 0 + ∑' j, live j)
      (fun h => by unfold rate;positivity)
    intro n
    apply le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.lt_two_pow_self (n:=n)).le)
      (fun _ _ _ => by unfold rate;positivity))
    rw [e]
    exact add_le_add le_rfl (y.sum_le_tsum _ (fun _ _ => Finset.sum_nonneg fun _ _ => by unfold rate;positivity))
  exact TurnSeries.not_summable bad (Summable.of_nonneg_of_le
    (fun _ => by unfold LeakSeries.term;positivity) partition (lossPaid.add v))

theorem often (bad : ∃ x, 0<x ∧ ¬Converges x) {b : ℕ → ℝ} (s : Summable b) :
    ∃ᶠ j in atTop, b j < live j := by
  by_contra v
  have u : ∀ᶠ j in atTop, live j≤b j := by simpa only [not_frequently,not_lt] using v
  apply diverges bad
  apply Summable.of_norm_bounded_eventually s
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [u] with j l
  rwa [Real.norm_of_nonneg (show 0≤live j from Finset.sum_nonneg fun _ _ => by unfold rate;positivity)]

def Allowed (j n : ℕ) := 2^j≤4*n ∧ 2*n≤2^j

theorem room : ∀ᶠ j in atTop, ∀ h∈rows j, ∀ n, Allowed j n →
    Fits h n ∧ n≤h/2 ∧ StripClock.span h≤n/7 := by
  obtain ⟨R,r⟩ := eventually_atTop.mp IslandPortTower.ready
  obtain ⟨B,b⟩ := eventually_atTop.mp (short 56)
  obtain ⟨A,a⟩ := eventually_atTop.mp (smallLog (56*32768))
  filter_upwards [eventually_ge_atTop (R+B+A)] with j v
  intro h m n f
  obtain ⟨l,u⟩ := Finset.mem_Ico.mp m
  rw [pow_succ] at u
  have := Nat.lt_two_pow_self (n:=j)
  have s := b h (by omega)
  have t : 56*step h≤h := by
    unfold step;rw [← mul_assoc]
    exact le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega : 0<h.log2+1)
      (by decide : 1≤3) |>.trans' (le_of_eq (pow_one _).symm))) (a h (by omega))
  unfold Allowed at f
  exact ⟨⟨r h (by omega),by omega,by omega⟩,by omega,by omega⟩

def Labeled (h n : ℕ) (M : Finset (ℕ × ℕ)) :=
  Matching h n M ∧ ∀ e∈M, ∃! q : ℤ × ℤ, Label n e.1 e.2 q.1 q.2

theorem pay : ∃ C : ℝ, 0<C ∧ ∀ᶠ j in atTop, ∀ h∈rows j, ∀ n, Allowed j n →
    ∃ M : Finset (ℕ × ℕ), Labeled h n M ∧
      rate keep h ≤ C*W j*relative n M.card := by
  obtain ⟨C,p,w⟩ := GuardClockThin.all
  refine ⟨(C+1)*4000000000,by positivity,?_⟩
  filter_upwards [room] with j v
  intro h m n a
  obtain ⟨f,u,t⟩ := v h m n a
  obtain ⟨M,r,c,y⟩ := ScaleMatching.existsMatching f
  refine ⟨M,⟨r,fun e b => tagged f t (r.1 e b)⟩,?_⟩
  have e : GuardClockThin.expense c ≤ charge h n M.card := by
    unfold GuardClockThin.expense charge
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right y (by positivity)) (by positivity)) (by positivity)
  have g := (w h n f c).trans (mul_le_mul_of_nonneg_left
    (e.trans (GuardMatchPower.compare f.1 u M.card)) p)
  rw [show StripLogCost.weight h=W j by unfold StripLogCost.weight W;rw [logEq m]] at g
  apply g.trans
  have q : 0≤(W j:ℝ)*relative n M.card := by unfold relative;positivity
  linarith only [q]

#print axioms diverges
#print axioms pay
end
end GuardMatchRows
