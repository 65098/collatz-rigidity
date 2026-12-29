-- Lean 4.30.0-rc2. One common clock for many shells. No orbit quantifiers in Test.
import GuardArmDrift
import TurnSeries
namespace GuardArmLayers
open CrossScale Clock24 GuardArmDrift GateTest WordCover OrbitWindows
open ChargeLanding PrimitiveRoots Filter

def Test (T x : ℕ) :=
  run x T≤2 ∧ 37*T+20 ≤ 8*odds (run (x+1) T) (9*T)
instance (T x : ℕ) : Decidable (Test T x) := by unfold Test;infer_instance

theorem ready {x n T : ℕ} (e : run x n=1) (l : n≤T) :
    run x T=1 ∨ run x T=2 := by
  rw [← Nat.add_sub_of_le l,shifted,e]
  exact GuardImpostor.pair _

theorem cool (x d : ℕ) (u : x=1 ∨ x=2) : 2*odds x d≤d+1 := by
  rcases u with rfl|rfl
  · exact tail d
  cases d with
  | zero => decide
  | succ d =>
    rw [Nat.add_comm,splitOdds,show run 2 1=1 by rfl,show odds 2 1=0 by rfl]
    have := tail d;omega

theorem hot {x T : ℕ} (p : 0<x) (q : ¬Converges x) (u : x≤2^(T+1)) :
    37*T+20≤8*odds (run x T) (9*T) := by
  have b := lower p q u (T+9*T)
  rw [splitOdds] at b
  have w : odds x T≤T := by
    clear b u
    induction T with
    | zero => exact Nat.le_refl _
    | succ t ih => rw [odds];omega
  omega

theorem permanent {x n : ℕ} (p : Boundary x) (f : First x n) :
    ∀ T≥n, Test T x := by
  intro T l
  have v := AdjacentBand.lower x n
  rw [f.1,mul_one] at v
  have w := Nat.pow_le_pow_right (by decide : 0<2) l
  exact ⟨by have := ready f.1 l;omega, hot (Nat.succ_pos _) p.2 (by
    rw [pow_succ];have := Nat.two_pow_pos T;omega)⟩

theorem witness {T x : ℕ} (p : 0<x) (f : Test T x) :
    (∃ n≤T+1, First x n) ∧ (∀ j≤T, run (x+1) j≠1) ∧
    8*odds (run x T) (9*T)+T+16 ≤ 8*odds (run (x+1) T) (9*T) := by
  have l := f.1
  have g := f.2
  have b := GateTest.pos x T p
  have w : run x T=1 ∨ run x T=2 := by omega
  have c : ∃ n, run x n=1 := by
    rcases w with e|e
    · exact ⟨_,e⟩
    exact ⟨T+1,by rw [run,e];rfl⟩
  obtain ⟨n,e,m⟩ := FloorUnion.least c
  refine ⟨⟨n,?_,e,m⟩,?_,by have := cool _ (9*T) w;omega⟩
  · rcases w with a|a
    · exact (m _ a).trans (Nat.le_succ _)
    exact m (T+1) (by rw [run,a];rfl)
  intro j v a
  have := cool _ (9*T) (ready a v)
  omega

theorem stable (x : ℕ) (p : 0<x) : ∀ᶠ T in atTop, Test T x ↔ Boundary x := by
  by_cases a : Converges x
  · by_cases b : Converges (x+1)
    · obtain ⟨j,e⟩ := b
      filter_upwards [eventually_ge_atTop j] with T l
      exact ⟨fun f => False.elim ((witness p f).2.1 j l e),fun f => False.elim (f.2 ⟨j,e⟩)⟩
    obtain ⟨n,e,m⟩ := FloorUnion.least a
    filter_upwards [eventually_ge_atTop n] with T l
    exact ⟨fun _ => ⟨a,b⟩,fun g => permanent g ⟨e,m⟩ T l⟩
  filter_upwards with T
  constructor
  · intro f
    obtain ⟨n,_,v⟩ := (witness p f).1
    exact False.elim (a ⟨n,v.1⟩)
  exact fun f => False.elim (a f.1)

#print axioms permanent
#print axioms witness
#print axioms stable

noncomputable def row (T h : ℕ) :=
  (tally (fun x => 2^h≤x ∧ Test T x) (2*2^h) : ℝ)/2^h
noncomputable def layers (T H : ℕ) := ∑ h ∈ Finset.range H, row T h

theorem eqCount (h : ℕ) : ∀ᶠ T in atTop, row T h=LeakSeries.term h := by
  have g (N : ℕ) : ∀ᶠ T in atTop,
      tally (fun x => 2^h≤x ∧ Test T x) N=tally (fun x => 2^h≤x ∧ Boundary x) N := by
    induction N with
    | zero => exact Eventually.of_forall fun _ => rfl
    | succ n ih =>
      have a : ∀ᶠ T in atTop, (2^h≤n ∧ Test T n) ↔ (2^h≤n ∧ Boundary n) := by
        by_cases l : 2^h≤n
        · simpa [l] using stable n ((Nat.two_pow_pos _).trans_le l)
        exact Eventually.of_forall fun _ => by simp [l]
      filter_upwards [ih,a] with T e f
      unfold tally at *
      rw [OddCharge.bill,OddCharge.bill.eq_2 _ n,e];simp only [f]
  filter_upwards [g (2*2^h)] with T e
  unfold row LeakSeries.term OrbitPower.shell
  rw [e]

theorem eqLayers (H : ℕ) :
    ∀ᶠ T in atTop, layers T H=∑ h ∈ Finset.range H, LeakSeries.term h := by
  induction H with
  | zero => exact Eventually.of_forall fun _ => rfl
  | succ H ih =>
    filter_upwards [ih,eqCount H] with T a b
    unfold layers at *
    rw [Finset.sum_range_succ,Finset.sum_range_succ,a,b]

theorem unbounded (bad : ∃ x, 0<x ∧ ¬Converges x) (C : ℝ) :
    ∃ H, ∀ᶠ T in atTop, C<layers T H := by
  have g : ∃ H, C<∑ h ∈ Finset.range H, LeakSeries.term h := by
    by_contra! f
    exact TurnSeries.not_summable bad
      (summable_of_sum_range_le (fun h => by unfold LeakSeries.term;positivity) f)
  obtain ⟨H,b⟩ := g
  refine ⟨H,?_⟩
  filter_upwards [eqLayers H] with T a
  rwa [a]

theorem criterion : (∀ x, 0<x → Converges x) ↔
    ∃ C : ℝ, ∀ H, ∃ᶠ T in atTop, layers T H≤C := by
  constructor
  · intro all
    refine ⟨0,fun H => Eventually.frequently ?_⟩
    filter_upwards [eqLayers H] with T a
    rw [a]
    apply Finset.sum_nonpos
    intro h _
    have v : (fun t => 2^h≤t ∧ Boundary t) = (fun _ : ℕ => False) := by
      funext t
      exact propext ⟨fun p => p.2.2 (all _ (Nat.succ_pos _)),False.elim⟩
    have z (n : ℕ) : tally (fun _ => False) n=0 := by
      unfold tally
      induction n with
      | zero => rfl
      | succ n ih => rw [OddCharge.bill,ih];simp [bit]
    unfold LeakSeries.term OrbitPower.shell
    rw [v,z];simp
  rintro ⟨C,b⟩ x p
  by_contra f
  obtain ⟨H,a⟩ := unbounded ⟨x,p,f⟩ C
  exact b H (a.mono fun _ g => not_le_of_gt g)

#print axioms unbounded
#print axioms criterion
end GuardArmLayers
