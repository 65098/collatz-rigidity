-- Lean 4.30.0-rc2. Amortise over record depths for a single source.
import IslandPortWidth
import StripClock
namespace IslandPortAverage
open CrossScale Clock24 OddCharge IslandRestart IslandLadder
noncomputable section

def err (x d t : ℕ) : ℝ :=
  ((top x t:ℝ)-base x t)/(3^odds x t*2^d)

theorem pos (x d t : ℕ) : 0≤err x d t :=
  div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (ordered x t))) (by positivity)

theorem step {x d t : ℕ} (p : ¬Hit d x t) :
    err x d (t+1) ≤ err x d t+1 := by
  unfold Hit at p
  have q : (2:ℝ)^t<3^odds x t*2^d := by exact_mod_cast lt_of_not_ge p
  unfold err
  rcases update x t with ⟨e,w,b⟩|⟨e,w,b⟩
  · rw [w,b,odds,e,Nat.add_zero];linarith
  rw [w,b,odds,e,pow_succ' (3:ℝ),mul_assoc 3]
  push_cast
  rw [div_le_iff₀ (by positivity),add_mul,mul_left_comm _ 3,div_mul_cancel₀ _ (by positivity)]
  linarith [show (0:ℝ)<2^t by positivity]

theorem interval {x d t u : ℕ} (p : ∀ i<t, ¬Hit d x i) (l : u≤t) :
    err x d t≤err x d u+(t-u:ℝ) := by
  induction t,l using Nat.le_induction with
  | base => simp
  | succ t _ ih =>
    have a := ih (fun i v => p i (by omega))
    have b := step (p t (by omega))
    push_cast;linarith

def Path (x M : ℕ) (T : ℕ → ℕ) := ∀ d≤M, First d x (T d)
theorem recur {x M d : ℕ} {T : ℕ → ℕ} (p : Path x M T) (l : d<M) :
    err x (d+1) (T (d+1)) ≤ err x d (T d)/2 + ((T (d+1):ℝ)-T d) := by
  have q := p (d+1) l
  have b := StripClock.first_le (p d l.le) q (by omega)
  have v : err x (d+1) (T d)=err x d (T d)/2 := by
    unfold err;rw [pow_succ (2:ℝ) d,← mul_assoc];field_simp
  rw [← v]
  exact interval q.2 b

theorem sum {x M : ℕ} {T : ℕ → ℕ} (p : Path x M T) :
    (∑ d ∈ Finset.range M, err x d (T d))+2*err x M (T M)≤2*T M := by
  induction M with
  | zero =>
    have e : T 0=0 := by
      by_contra! g
      exact (p 0 le_rfl).2 0 (by omega) (by simp [Hit,odds])
    simp [e,err,top,base,run,odds]
  | succ M ih =>
    have v := ih (fun d l => p d (by omega))
    have w := recur p (Nat.lt_succ_self M)
    rw [Finset.sum_range_succ];linarith

theorem paths {x h M k : ℕ} (g : ¬Fail k h x) (p : 0<k) (a : M+7*k≤h) :
    ∃ T, Path x M T ∧ T M≤6*h := by
  have u (d : ℕ) : ∃ t≤6*h, d≤M → First d x t := by
    by_cases l : d≤M
    · obtain ⟨t,q,f⟩ := IslandLadderPort.ceiling (d:=d) g p (by omega)
      exact ⟨t,q,fun _ => f⟩
    exact ⟨0,by omega,fun j => False.elim (l j)⟩
  choose T l f using u
  exact ⟨T,f,l M⟩
#print axioms sum
end
end IslandPortAverage
