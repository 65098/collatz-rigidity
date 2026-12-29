-- Lean 4.30.0-rc2. Conditional sums on one prefix at all horizons.
import StripWidths
import ForestMassGrid
namespace StripVolume
open ActiveWalk StripWidths StripLaw GuardRankNoise ForestReturn IslandPortReturn Classical
open CrossScale Clock24 ChargeLanding PrimitiveRoots
noncomputable section

def low (K j : ℕ) := (DepthPool.pool j).filter (fun y => StripWidths.gap j y≤K)
def high (K j : ℕ) := (DepthPool.pool j).filter (fun y => K<StripWidths.gap j y)

theorem lowFlag {i x : ℕ} {s : S} (p : front i x s) (K n : ℕ) :
    ((fiber (low K) i x (i+n)).card:ℝ)/2^n ≤ tree (flag K) n s := by
  let a := arm x (i+1)
  let b := arm (x+1) (i+1)
  have e : frac K n a b=tree (flag K) n s := by
    rcases p with p|p
    · exact fracEq _ _ _ _ _ p
    rw [ActiveWalk.sym];exact fracEq _ _ _ _ _ p
  rw [← e,frac,count]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply Finset.card_le_card_of_injOn (fun y => y/2^(i+1))
  · intro y d
    obtain ⟨v,t⟩ := Finset.mem_filter.mp d
    obtain ⟨z,k⟩ := Finset.mem_filter.mp v
    have l := Finset.mem_range.mp (GuardBloomCost.fitsPool _ z)
    have u := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp z).1).1).2.1.1.2
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      ((Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr ?_),?_⟩
    · rw [← pow_add,show n+(i+1)=i+n+1 by omega];exact l
    have j := StripIntercept.never (fun q => u.2 (q.mp u.1)) (i+1+n) (i+1+n)
    have f := DeepFork.shadow x (y/2^(i+1)) (i+1)
    have g := DeepFork.shadow (x+1) (y/2^(i+1)) (i+1)
    have r := Nat.mod_add_div y (2^(i+1))
    rw [t] at r
    rw [r] at f
    rw [Nat.add_right_comm,r] at g
    unfold StripWidths.gap AdjacentSmall.gap at k
    rw [show i+n+1=i+1+n by omega,splitOdds,splitOdds (y+1),f.1,f.2,g.1,g.2] at k
    rw [shifted,shifted (y+1),f.2,g.2] at j
    exact ⟨fun m => j m.1,k⟩
  · intro y d z f q
    dsimp only at q
    have t := Nat.mod_add_div y (2^(i+1))
    rw [(Finset.mem_filter.mp d).2,q,← (Finset.mem_filter.mp f).2,Nat.mod_add_div] at t
    exact t.symm

theorem liveFlag {i x : ℕ} {s : S} (p : front i x s) (n : ℕ) :
    ((fiber DepthPool.pool i x (i+n)).card:ℝ)/2^n ≤ tree live n s := by
  let k := i+n+1
  have e : low k (i+n)=DepthPool.pool (i+n) := by
    apply Finset.filter_true_of_mem
    intro y _
    have a := StripLiftRisk.oddLe y k
    have b := StripLiftRisk.oddLe (y+1) k
    unfold StripWidths.gap AdjacentSmall.gap
    unfold k at *;omega
  have u := lowFlag p k n
  unfold fiber at u ⊢
  rw [e] at u
  have cap (K m : ℕ) (v : S) : tree (flag K) m v ≤ tree live m v := by
    induction m generalizing v with
    | zero =>
      by_cases f : v=dead
      · subst v;simp [tree,flag,live]
      simp only [tree,live,if_neg f,flag];split <;> norm_num
    | succ m ih => rw [tree,tree,mean,mean];linarith [ih (L v),ih (R v)]
  exact u.trans (cap k n s)

theorem reindex (S : ℕ → Finset ℕ) (i x H : ℕ) (f : ℕ → ℝ)
    (p : ∀ n, ((fiber S i x (i+n)).card:ℝ)/2^n≤f n) :
    volume S i x H ≤ ∑ n∈Finset.range (H-i), f n := by
  let A := (Finset.range H).filter (fun j => i≤j)
  apply le_trans (b:=∑ j∈A, f (j-i))
  · apply Finset.sum_le_sum
    intro j a
    simpa only [Nat.add_sub_of_le (Finset.mem_filter.mp a).2] using p (j-i)
  apply le_of_eq
  apply Finset.sum_bij (fun j _ => j-i)
  · intro j b
    obtain ⟨a,l⟩ := Finset.mem_filter.mp b
    exact Finset.mem_range.mpr (by have := Finset.mem_range.mp a;omega)
  · intro j a k b e
    have := (Finset.mem_filter.mp a).2
    have h := (Finset.mem_filter.mp b).2
    omega
  · intro n t
    have := Finset.mem_range.mp t
    exact ⟨i+n,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),by omega⟩,by omega⟩
  · intro j _;rfl

theorem budget (D : Budget) (s : S) (K N : ℕ) :
    ∑ n∈Finset.range N, tree (flag K) n s ≤ 14*((K:ℝ)+1)*height D s := by
  apply (Sharp.spend D _ _ _).trans
  apply (Sharp.capCharge D _ _).trans
  have a : ((min s.1 K:ℕ):ℝ)≤level s := by unfold level;exact_mod_cast min_le_left _ _
  apply mul_le_mul (Sharp.capCost _).2 _ (add_nonneg (D.free _) (Nat.cast_nonneg _)) (by unfold width;positivity)
  unfold height;linarith

theorem lowBound (D : Budget) {i x : ℕ} {s : S} (p : front i x s) (K H : ℕ) :
    volume (low K) i x H ≤ 14*((K:ℝ)+1)*height D s :=
  (reindex _ _ _ _ _ (lowFlag p K)).trans (budget D _ _ _)

theorem split (i x H K : ℕ) :
    volume DepthPool.pool i x H ≤ volume (low K) i x H + volume (high K) i x H := by
  unfold volume
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [← Nat.cast_add]
  apply Nat.cast_le.mpr
  apply le_trans _ (Finset.card_union_le _ _)
  apply Finset.card_le_card
  intro y v
  obtain ⟨a,b⟩ := Finset.mem_filter.mp v
  rcases le_or_gt (StripWidths.gap j y) K with l|l
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨a,l⟩,b⟩)
  exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨a,l⟩,b⟩)

#print axioms lowBound
#print axioms liveFlag
end
end StripVolume
