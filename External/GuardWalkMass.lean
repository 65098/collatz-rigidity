-- Lean 4.30.0-rc2. An exact finite count, uniform in the prescribed prefix.
import GuardWalkProb
namespace GuardWalkMass
open GuardRankReal GuardRankNoise GuardRankNormal GuardWalkProb ActiveWalk SummitTree
open CrossScale Clock24 Classical
noncomputable section

def wins (a b : Arm) (n : ℕ) := (Finset.range (2^n)).filter (fun r => ¬miss a b n r)

theorem oddsLe (x n : ℕ) : odds x n≤n := by
  induction n with
  | zero => exact le_rfl
  | succ i ih => rw [odds];omega

theorem cover {a b : Arm} {s : S} (p : MatchState a b s) {n : ℕ}
    (u : tree live n s≤1/2) : 2^n≤2*(wins a b n).card := by
  let K := a.p+b.p+2*n
  have z (m : ℕ) (v : S) : tree (flag K) m v≤tree live m v := by
    induction m generalizing v with
    | zero =>
      by_cases f : v=dead
      · subst v;simp [tree,flag,live]
      simp only [tree,live,if_neg f,flag];split <;> norm_num
    | succ m ih => rw [tree,tree,mean,mean];linarith [ih (L v),ih (R v)]
  have q : frac K n a b≤1/2 := by
    rcases p with p|p
    · rw [fracEq _ _ _ _ _ p];exact (z n s).trans u
    rw [sym,fracEq _ _ _ _ _ p];exact (z n s).trans u
  have eq : near K n a b=miss a b n := by
    funext i
    have := oddsLe (val a i) n
    have v := oddsLe (val b i) n
    unfold near ActiveWalk.index K
    exact propext (and_iff_left (by omega))
  let B := (Finset.range (2^n)).filter (miss a b n)
  have t : (PrimitiveRoots.tally (miss a b n) (2^n):ℝ)=B.card := by
    unfold B;rw [GuardArmWalk.asSum,← Finset.sum_boole];simp [WordCover.bit]
  unfold frac at q
  rw [eq,t,div_le_div_iff₀ (by positivity) (by positivity),one_mul] at q
  have v : B.card*2≤2^n := by exact_mod_cast q
  have w : B.card+(wins a b n).card=2^n :=
    (Finset.card_filter_add_card_filter_not _).trans (Finset.card_range _)
  omega

theorem pair (x n : ℕ) :
    ∃ s, MatchState (arm x n) (arm (x+1) n) s ∧
      GuardRankReal.small (size n n) s ∧ s.1=AdjacentSmall.gap x n := by
  have p (y) : Regular n y n := by
    intro i l;have := oddsLe y i;omega
  rcases le_total (odds x n) (odds (x+1) n) with l|l
  · obtain ⟨s,u,t⟩ := matched (p x) (p (x+1)) (Nat.add_sub_of_le l).symm (by omega) (by omega)
    have v : odds (x+1) n=odds x n+s.1 := u.1
    exact ⟨s,.inl u,t,by unfold AdjacentSmall.gap;omega⟩
  obtain ⟨s,u,t⟩ := matched (p (x+1)) (p x) (Nat.add_sub_of_le l).symm (by omega) (by omega)
  have v : odds x n=odds (x+1) n+s.1 := u.1
  exact ⟨s,.inr u,t,by unfold AdjacentSmall.gap;omega⟩

def Sync (x n t r : ℕ) := ∀ y : ℕ, y%2^(n+t)=x+2^n*r →
    run y (n+t)=run (y+1) (n+t) ∧ odds y (n+t)=odds (y+1) (n+t)

theorem sync {n t x r : ℕ} (e : r∈wins (arm x n) (arm (x+1) n) t) : Sync x n t r := by
  have g := meet (Finset.mem_filter.mp e).2
  intro y b
  have a := DeepFork.shadow (y%2^(n+t)) (y/2^(n+t)) (n+t)
  have f := DeepFork.shadow (y%2^(n+t)+1) (y/2^(n+t)) (n+t)
  rw [Nat.mod_add_div,b] at a
  rw [add_right_comm _ 1,Nat.mod_add_div,b] at f
  exact ⟨a.2.trans (by rw [g.1,g.2];exact f.2.symm),a.1.trans (g.2.trans f.1.symm)⟩

def Half (x n t : ℕ) := 2^t≤2*((Finset.range (2^t)).filter (Sync x n t)).card

theorem uniform : ∃ C : ℕ, ∀ n x u : ℕ, x<2^n → 1≤u → size n n≤u^2 →
    AdjacentSmall.gap x n≤u → Half x n (steps C u (size n n)) := by
  obtain ⟨C,a⟩ := existsClock
  refine ⟨C,?_⟩
  intro n x u _ p l b
  obtain ⟨s,v,m,e⟩ := pair x n
  have q := cover v (a _ _ s m p l (e.trans_le b))
  apply q.trans
  apply Nat.mul_le_mul_left
  apply Finset.card_le_card
  exact fun _ t => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp t).1,sync t⟩
#print axioms cover
#print axioms uniform
end
end GuardWalkMass
