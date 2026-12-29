-- Lean 4.30-rc2. No bounded number of moving gates can cover the residual.
import GuardClockLow
import ExitOutside
import IslandRestartStrip
namespace GuardClockGates
open GuardClockWall GuardClockExit GuardClockLow GuardArmStrip GuardRunStack ExitRecord
open CrossScale Clock24 GateTest InverseExit OrbitWindows Filter PrimitiveRoots Classical WordCover
noncomputable section

def P (h x : ℕ) := ((2^h≤x ∧ Boundary x) ∧ Both h x) ∧ ¬IslandRestartMass.failure h x

theorem rich (bad : ∃ x, 0<x ∧ ¬Converges x) : ¬Summable (rate P) :=
  IslandRestartStrip.retain _ (GuardClockWall.transfer (fun h x => 2^h≤x ∧ Boundary x)
    (TurnSeries.not_summable bad))

def Free (B D : ℕ → ℕ) (S : Finset ℕ) (x : ℕ) :=
  ∀ A∈S, ∀ K, A≤K → K≤D A → ∀ a,
    ¬Bill (B A) A K x a ∧ ¬Bill (B A) A K (x+1) a

theorem upper {x A K L a : ℕ} (z : 3≤A) (m : A≤K) (l : x≤L) :
    ¬Bill L A K x a := by
  rintro ⟨y,i,t,u,v,w⟩
  have e : i=0 := by
    by_contra! b
    have := u.2.2 0 (by omega)
    rw [run] at this;omega
  subst i;rw [odds,zero_add] at w
  have := few (show hit y A K from ⟨a,t,v,w⟩)
  omega

theorem lower (B D : ℕ → ℕ) (M : ℕ) :
    ∃ N, ∀ h≥N, ∀ x, P h x → ∀ S : Finset ℕ, (∀ A∈S, A<M) → Free B D S x := by
  let r := (Finset.range M).sup (fun A => B A+D A)
  refine ⟨4*r+2,?_⟩
  intro h l x p S f A m K _ v a
  have b : B A+D A≤r := Finset.le_sup (f:=fun A => B A+D A) (Finset.mem_range.mpr (f A m))
  have y : B A≤2^(h/2) := le_trans (by omega : B A≤h/2) Nat.lt_two_pow_self.le
  have u := p.1.1.1
  exact ⟨fun w => by have := (bill u p.1.2.1 y w).1;omega,
    fun w => by have := (bill (u.trans (Nat.le_succ x)) p.1.2.2 y w).1;omega⟩

def block (B D : ℕ → ℕ) (S : Finset ℕ) (H : ℕ) :=
  ∑ h ∈ Finset.range H, rate (fun j x => P j x ∧ Free B D S x) h

theorem grow (B D : ℕ → ℕ) {S S' : Finset ℕ} {H J : ℕ} (l : H≤J)
    (e : ∀ x<2^H, Free B D S x → Free B D S' x) :
    block B D S H≤block B D S' J := by
  unfold block
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono l)
    (fun _ _ _ => by unfold rate;positivity))
  apply Finset.sum_le_sum
  intro h m
  unfold rate;apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr;unfold tally;apply HubVariance.mono
  intro x v
  have a : 2*2^h≤2^H := by
    rw [← pow_succ'];exact Nat.pow_le_pow_right (by decide) (Finset.mem_range.mp m)
  by_cases p : P h x ∧ Free B D S x
  · simp [bit,p.1,p.2,e x (v.trans_le a) p.2]
  simp [bit,p]

theorem avoid (bad : ∃ x, 0<x ∧ ¬Converges x) (B D : ℕ → ℕ)
    (g : Tendsto B atTop atTop) (C : ℝ) (k : ℕ) :
    ∃ H, ∀ S : Finset ℕ, S.card≤k → C<block B D S H := by
  induction k with
  | zero =>
    have a : ∃ H, C<∑ h ∈ Finset.range H, rate P h := by
      by_contra! f
      exact rich bad (summable_of_sum_range_le (fun h => by unfold rate;positivity) f)
    obtain ⟨H,v⟩ := a
    refine ⟨H,fun S l => ?_⟩
    have m := Finset.card_eq_zero.mp (by omega : S.card=0)
    subst S;simpa [block,Free] using v
  | succ k ih =>
    obtain ⟨H,f⟩ := ih
    obtain ⟨M,r⟩ := eventually_atTop.1 (g.eventually (eventually_ge_atTop (2^H)))
    obtain ⟨N,u⟩ := lower B D (M+3)
    have a : ∃ J, C<∑ h ∈ Finset.range J, rate P (h+N) := by
      by_contra! b
      exact rich bad ((summable_nat_add_iff N).mp
        (summable_of_sum_range_le (fun h => by unfold rate;positivity) b))
    obtain ⟨J,v⟩ := a
    refine ⟨H+(N+J),?_⟩
    intro S l
    by_cases z : ∃ A∈S, M+3≤A
    · obtain ⟨A,m,b⟩ := z
      have w : (S.erase A).card≤k := by rw [Finset.card_erase_of_mem m];omega
      apply (f _ w).trans_le
      apply grow B D (by omega)
      intro x c y i t K d q a
      by_cases o : i=A
      · subst i
        have e := r A (by omega)
        exact ⟨upper (by omega) d (by omega),upper (by omega) d (by omega)⟩
      exact y _ (Finset.mem_erase.mpr ⟨o,t⟩) _ d q a
    push Not at z
    apply lt_of_lt_of_le _ (grow B D (S:=S) (H:=N+J) (by omega) (fun _ _ w => w))
    unfold block
    rw [Finset.sum_range_add]
    apply lt_add_of_nonneg_of_lt (Finset.sum_nonneg fun _ _ => by unfold rate;positivity)
    apply v.trans_le
    apply Finset.sum_le_sum
    intro h _
    rw [add_comm h N]
    unfold rate
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Nat.cast_le.mpr;unfold tally;apply HubVariance.mono
    intro x _
    by_cases p : P (N+h) x
    · simp [bit,p,u _ (by omega) _ p S z]
    simp [bit,p]

#print axioms avoid

def scan (B D : ℕ → ℕ) (S : Finset ℕ) (T L H : ℕ) :=
  ∑ h ∈ Finset.range H, rate (fun j x =>
    (GuardClockMeter.remain T L j x ∧ ¬IslandRestartMass.failure j x) ∧ Free B D S x) h

theorem persistent (bad : ∃ x, 0<x ∧ ¬Converges x) (B D : ℕ → ℕ)
    (g : Tendsto B atTop atTop) (C : ℝ) (k : ℕ) :
    ∃ H, ∀ᶠ T in atTop, ∀ L, ∀ S : Finset ℕ, S.card≤k → C<scan B D S T L H := by
  obtain ⟨H,a⟩ := avoid bad B D g C k
  have u (N : ℕ) : ∀ᶠ T in atTop, ∀ x<N, 0<x → ∀ L, Strip T L x ↔ Boundary x := by
    induction N with
    | zero => exact Eventually.of_forall fun _ _ l => by omega
    | succ n ih =>
      by_cases v : 0<n
      · filter_upwards [ih,exactPoint v] with T i j
        intro x l p
        by_cases w : x=n
        · subst x;exact j
        exact i x (by omega) p
      exact Eventually.of_forall fun _ _ l p => by omega
  refine ⟨H,?_⟩
  filter_upwards [u (2^H)] with T f
  intro L S l
  apply (a S l).trans_le
  apply Finset.sum_le_sum
  intro h m
  have b : 2*2^h≤2^H := by
    rw [← pow_succ'];exact Nat.pow_le_pow_right (by decide) (Finset.mem_range.mp m)
  unfold rate
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr;unfold tally;apply HubVariance.mono
  intro x v
  by_cases z : 2^h≤x
  · have e := f x (v.trans_le b) ((Nat.two_pow_pos _).trans_le z) L
    simp only [P,GuardClockMeter.remain,e];exact le_rfl
  simp [P,bit,z]

theorem uniform (bad : ∃ x, 0<x ∧ ¬Converges x) (B D : ℕ → ℕ)
    (g : Tendsto B atTop atTop) (C : ℝ) (k : ℕ) :
    ∀ᶠ T in atTop, ∀ L, ∀ S : Finset ℕ, S.card≤k → C<scan B D S T L (T+2) := by
  obtain ⟨H,a⟩ := persistent bad B D g C k
  filter_upwards [a,eventually_ge_atTop H] with T v l
  intro L S b
  exact (v L S b).trans_le (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (by omega : H≤T+2)) (fun _ _ _ => by unfold rate;positivity))

#print axioms persistent
#print axioms uniform
end
end GuardClockGates
