-- Lean 4.30-rc2. Same origins across all observation clocks in a finite interval.
import GuardArmCommon
namespace GuardArmStrip
open CrossScale Clock24 GateTest WordCover OrbitWindows GuardArmLayers GuardArmCommon
open PrimitiveRoots Filter

def Strip (T L x : ℕ) := ∀ j : Fin (L+1), Test (T+j.val) x
instance (T L x : ℕ) : Decidable (Strip T L x) := by unfold Strip;infer_instance

theorem ends {x T L : ℕ} (s : Strip T L x) (p : 0<x) :
    (∃ n≤T+1, GuardArmDrift.First x n) ∧
      (∀ j, run (x+1) j=1 → 5*(T+L)+16≤4*j) := by
  have a : Test T x := s ⟨0,by omega⟩
  have b : Test (T+L) x := s ⟨L,by omega⟩
  exact ⟨(witness p a).1,fun _ e => late b p e⟩

theorem exactPoint {x : ℕ} (p : 0<x) :
    ∀ᶠ T in atTop, ∀ L, Strip T L x ↔ Boundary x := by
  obtain ⟨n,r⟩ := eventually_atTop.1 (stable x p)
  filter_upwards [eventually_ge_atTop n] with T l
  intro L
  exact ⟨fun f => (r T l).mp (f ⟨0,by omega⟩),
    fun b j => (r (T+j.val) (by omega)).mpr b⟩

noncomputable def mass (T L H : ℕ) := ∑ h ∈ Finset.range H,
  (tally (fun x => 2^h≤x ∧ Strip T L x) (2*2^h) : ℝ)/2^h

theorem same (H : ℕ) : ∀ᶠ T in atTop, ∀ L,
    mass T L H=∑ h ∈ Finset.range H, LeakSeries.term h := by
  have g (h N : ℕ) : ∀ᶠ T in atTop, ∀ L,
      tally (fun x => 2^h≤x ∧ Strip T L x) N=tally (fun x => 2^h≤x ∧ Boundary x) N := by
    induction N with
    | zero => exact Eventually.of_forall fun _ _ => rfl
    | succ n ih =>
      have a : ∀ᶠ T in atTop, ∀ L, (2^h≤n ∧ Strip T L n) ↔ (2^h≤n ∧ Boundary n) := by
        by_cases l : 2^h≤n
        · simpa [l] using exactPoint ((Nat.two_pow_pos _).trans_le l)
        exact Eventually.of_forall fun _ _ => by simp [l]
      filter_upwards [ih,a] with T e f
      intro L
      unfold tally at *
      rw [OddCharge.bill,OddCharge.bill.eq_2 _ n,e L];simp only [f L]
  induction H with
  | zero => exact Eventually.of_forall fun _ _ => rfl
  | succ H ih =>
    filter_upwards [ih,g H (2*2^H)] with T a b
    intro L
    unfold mass at *
    rw [Finset.sum_range_succ,Finset.sum_range_succ,a L,b L]
    rfl

theorem persistent (bad : ∃ x, 0<x ∧ ¬Converges x) (C : ℝ) :
    ∃ H, ∀ᶠ T in atTop, ∀ L, C<mass T L H := by
  obtain ⟨H,a⟩ := unbounded bad C
  refine ⟨H,?_⟩
  filter_upwards [a,eqLayers H,same H] with T b e f
  intro L
  rwa [f L,← e]

noncomputable def total (T L : ℕ) := mass T L (T+2)

theorem uniform (bad : ∃ x, 0<x ∧ ¬Converges x) (C : ℝ) :
    ∀ᶠ T in atTop, ∀ L, C<total T L := by
  obtain ⟨H,a⟩ := persistent bad C
  filter_upwards [a,eventually_ge_atTop H] with T b l
  intro L
  apply lt_of_lt_of_le (b L)
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (by omega : H≤T+2)) (fun _ _ _ => by positivity)

theorem extinct (all : ∀ x, 0<x → Converges x) (T : ℕ) :
    ∀ᶠ L in atTop, total T L=0 := by
  have g (N : ℕ) : ∀ᶠ L in atTop, ∀ x<N, 0<x → ¬Strip T L x := by
    induction N with
    | zero => exact Eventually.of_forall fun _ _ l => by omega
    | succ n ih =>
      obtain ⟨j,v⟩ := all (n+1) (Nat.succ_pos n)
      filter_upwards [ih,eventually_ge_atTop j] with L a b
      intro x l p s
      by_cases e : x=n
      · subst x
        have := (ends s p).2 _ v
        omega
      exact a x (by omega) p s
  filter_upwards [g (2^(T+2))] with L r
  unfold total mass
  apply Finset.sum_eq_zero
  intro h m
  have b : 2*2^h≤2^(T+2) := by
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by decide) (Finset.mem_range.mp m)
  have u : tally (fun x => 2^h≤x ∧ Strip T L x) (2*2^h)=0 := by
    apply Nat.eq_zero_of_le_zero
    apply FloorUnion.cover _ (fun _ _ => False)
    · exact fun x l s => False.elim (r x (l.trans_le b) ((Nat.two_pow_pos _).trans_le s.1) s.2)
    intro j l;omega
  rw [u];simp

theorem criterion : (∀ x, 0<x → Converges x) ↔
    ∃ C : ℝ, ∃ᶠ T in atTop, ∃ L, total T L≤C := by
  constructor
  · intro a
    refine ⟨0,Eventually.frequently (Eventually.of_forall fun T => ?_)⟩
    obtain ⟨L,g⟩ := (extinct a T).exists
    exact ⟨L,g.le⟩
  rintro ⟨C,g⟩ x p
  by_contra e
  exact g ((uniform ⟨x,p,e⟩ C).mono fun _ u ⟨L,b⟩ => not_le_of_gt (u L) b)

#print axioms uniform
#print axioms criterion
end GuardArmStrip
