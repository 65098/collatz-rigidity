-- Lean 4.30.0-rc2, joint cache LowShellGoal and StripRoot.
import LowShellGoal
import StripRoot

namespace StripMinimum
open CrossScale Clock24 GateTest WordCover OrbitWindows GuardArmLayers GuardArmStrip
open PrimitiveRoots OddCharge Filter CollatzGoal
noncomputable section

def OpenEdge (T x : ℕ) := run x T ≤ 2 ∧ ¬Converges (x+1)

theorem stays {T U x : ℕ} (p : 0<x) (l : T≤U) (e : run x T≤2) : run x U≤2 := by
  have m := GateTest.pos x T p
  rcases show run x T=1 ∨ run x T=2 by omega with a|a
  · have := ready a l; omega
  rcases eq_or_lt_of_le l with rfl|b
  · exact e
  have r : run x (T+1)=1 := by rw [run,a];rfl
  have := ready r b
  omega

theorem survives {T x : ℕ} (p : 0<x) (u : x<2^(T+1)) (o : OpenEdge T x) :
    ∀ L, Strip T L x := by
  intro L j
  exact ⟨stays p (by omega) o.1,hot (Nat.succ_pos _) o.2
    (Nat.le_trans u (Nat.pow_le_pow_right (by decide : 0<2) (by omega)))⟩

theorem clear {T x J L : ℕ} (p : 0<x) (g : Strip T L x)
    (b : 4*J<5*(T+L)+16) : ∀ j≤J, run (x+1) j≠1 := by
  intro j v e
  have := (ends g p).2 _ e
  omega

theorem exact {T x : ℕ} (p : 0<x) (u : x<2^(T+1)) :
    ∀ᶠ L in atTop, Strip T L x ↔ OpenEdge T x := by
  by_cases a : Converges (x+1)
  · obtain ⟨j,e⟩ := a
    filter_upwards [eventually_ge_atTop j] with L l
    exact ⟨fun s => False.elim (clear (J:=j) p s (by omega) j le_rfl e),
      fun o => False.elim (o.2 ⟨j,e⟩)⟩
  filter_upwards with L
  exact ⟨fun s => ⟨(s ⟨0,by omega⟩).1,a⟩,fun o => survives p u o L⟩

def limitRow (T h : ℕ) :=
  (tally (fun x => 2^h≤x ∧ OpenEdge T x) (2*2^h) : ℝ)/2^h

def depth (T : ℕ) := (5*T+11)/12
def floorMass (T : ℕ) := ∑ h ∈ Finset.range (depth T), limitRow T h

theorem low (T L : ℕ) : lowMass T L = mass T L (depth T) := by
  rw [low_eq]
  unfold mass
  refine (Finset.sum_subset (s₁:=Finset.range (depth T)) (s₂:=Finset.range (T+2))
    (f:=fun h => if 12*h<5*T then GuardRunStack.rate (fun j x => 2^j≤x ∧ Strip T L x) h
      else 0) (Finset.range_mono (by unfold depth;omega)) ?_).symm.trans ?_
  · intro i _ h
    exact if_neg (by simp [depth] at h;omega)
  · apply Finset.sum_congr rfl
    intro i g
    have b : 12*i<5*T := by simp [depth] at g;omega
    rw [if_pos b]; rfl

theorem settled (T : ℕ) : ∀ᶠ L in atTop, lowMass T L = floorMass T := by
  have a (h : ℕ) (v : h<depth T) (n : ℕ) (l : n≤2*2^h) : ∀ᶠ L in atTop,
      tally (fun x => 2^h≤x ∧ Strip T L x) n =
      tally (fun x => 2^h≤x ∧ OpenEdge T x) n := by
    induction n with
    | zero => exact Eventually.of_forall fun _ => rfl
    | succ n ih =>
      have e : ∀ᶠ L in atTop, (2^h≤n ∧ Strip T L n) ↔ (2^h≤n ∧ OpenEdge T n) := by
        by_cases w : 2^h≤n
        · have u : n<2^(T+1) := by
            have b := Nat.pow_le_pow_right (by decide : 0<2)
              (show h+1≤T+1 by unfold depth at v;omega)
            rw [pow_succ'] at b; omega
          simpa [w] using exact ((Nat.two_pow_pos h).trans_le w) u
        exact Eventually.of_forall fun _ => by simp [w]
      filter_upwards [ih (by omega), e] with L k z
      unfold tally at *
      rw [bill,bill.eq_2 _ n,k]; simp only [z]
  have b (m : ℕ) (l : m≤depth T) : ∀ᶠ L in atTop, mass T L m =
      ∑ h ∈ Finset.range m, limitRow T h := by
    induction m with
    | zero => exact Eventually.of_forall fun _ => by simp [mass]
    | succ m ih =>
      filter_upwards [ih (by omega),a m l (2*2^m) le_rfl] with L w e
      unfold mass at *
      rw [Finset.sum_range_succ,Finset.sum_range_succ,w,e];rfl
  simpa only [low,floorMass] using b (depth T) le_rfl

theorem batch (U : ℕ) : ∀ᶠ L in atTop, ∀ T≤U, lowMass T L = floorMass T := by
  induction U with
  | zero =>
    filter_upwards [settled 0] with L a T b
    rwa [show T=0 by omega]
  | succ U ih =>
    filter_upwards [ih,settled (U+1)] with L a b T l
    rcases eq_or_lt_of_le l with rfl|h
    · exact b
    · exact a T (by omega)

theorem smaller (T : ℕ) {L M : ℕ} (l : L ≤ M) : lowMass T M ≤ lowMass T L := by
  rw [low,low]
  apply Finset.sum_le_sum
  intro h _
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply HubVariance.mono
  intro x _
  by_cases e : 2^h≤x ∧ Strip T M x
  · have b : 2^h≤x ∧ Strip T L x := ⟨e.1,fun j => e.2 ⟨j.val,by omega⟩⟩
    simp [bit,e,b]
  simp [bit,e]

theorem minimum (T L : ℕ) : floorMass T ≤ lowMass T L := by
  obtain ⟨M,e,l⟩ := ((settled T).and (eventually_ge_atTop L)).exists
  rw [← e]
  exact smaller _ l

theorem mono : Monotone floorMass := by
  intro T U l
  unfold floorMass
  refine (Finset.sum_le_sum (g:=limitRow U) ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by unfold depth; omega))
    (fun _ _ _ => by unfold limitRow;positivity))
  intro h _
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply HubVariance.mono
  intro x _
  by_cases e : 2^h≤x ∧ OpenEdge T x
  · have b : 2^h≤x ∧ OpenEdge U x :=
      ⟨e.1,stays ((Nat.two_pow_pos h).trans_le e.1) l e.2.1,e.2.2⟩
    simp [bit,e,b]
  simp [bit,e]

theorem bound_iff : FinalBound ↔ ∃ C : ℝ, ∀ T, floorMass T ≤ C := by
  rw [low_criterion]
  constructor
  · rintro ⟨C,g⟩
    refine ⟨C,fun T => ?_⟩
    obtain ⟨U,⟨L,v⟩,l⟩ := (g.and_eventually (eventually_ge_atTop T)).exists
    exact (mono l).trans ((minimum U L).trans v)
  · rintro ⟨C,g⟩
    exact ⟨C,Eventually.frequently (Eventually.of_forall fun T =>
      (settled T).exists.imp fun L e => e.le.trans (g T))⟩

#print axioms batch
#print axioms minimum
#print axioms mono
#print axioms bound_iff
end
end StripMinimum
