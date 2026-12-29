-- Lean 4.30.0-rc2. Joint lane with repeated real predecessors, no early anchor and the dyadic visit cut.
import StripAnchor
import IslandPortVisitLane
namespace StripLateAnchor
open StripAnchor StripReturnLane IslandPortEarliestFee IslandPortLateFee IslandPortThin
open GuardSourceTower ForestFast ForestWindow Classical Filter GateTest CrossScale
noncomputable section

def cube (n : ℕ) := (n+1)^3
variable (K : ℕ → ℕ → ℕ → ℕ) (T : ℕ → ℕ)
def extra (j : ℕ) := loss orbit j ∪ IslandPortVisitLane.cut K T j
def kept (j : ℕ) := repeatSet K T cube id j \ extra K T j
def target (R : ℝ) := ∀ i x H, x∈low base 0 i →
  amount (lane T (kept K T)) i x H ≤ R*StripStopping.fee i x

theorem control (a : Monotone T) {R : ℝ} (c : 0≤R) (g : target K T R) :
    Summable (mass (long T base)) := by
  have sub : ∀ j, mark K T j ⊆ DepthPool.pool j := fun j =>
    (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have v := StripReturn.paid sub cubic.1 cubic.2.1 cubic.2.2
  have t := ForestLane.paid (S:=kept K T) a c g
  have pay : Summable (mass (extra K T)) :=
    ForestWindowGrid.unionPaid (StripAnchor.paid orbitFits) (IslandPortVisitLane.paid K T)
  apply Summable.of_nonneg_of_le (fun j => by unfold mass;positivity) _
    ((ForestFast.paid K).add (v.add (pay.add t)))
  intro j
  have d : long T base j ⊆ removed K j ∪ (StripReturn.few (mark K T) cube id j ∪
      (extra K T j ∪ long T (kept K T) j)) := by
    intro y l
    obtain ⟨w,z⟩ := Finset.mem_filter.mp l
    by_cases h : y∈removed K j
    · exact Finset.mem_union_left _ h
    have m : y∈mark K T j := Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr
      ⟨(Finset.mem_sdiff.mp w).1,h⟩,z⟩
    apply Finset.mem_union_right
    by_cases e : StripReturn.many (mark K T) cube id j y
    · apply Finset.mem_union_right
      by_cases u : y∈extra K T j
      · exact Finset.mem_union_left _ u
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨m,e⟩,u⟩,z⟩)
    exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨m,e⟩)
  simp only [mass,← add_div,← Nat.cast_add]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr ((Finset.card_le_card d).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_left ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left (Finset.card_union_le _ _) _)) _)))) (by positivity)

theorem large {j n w : ℕ} (a : 96≤n) (b : j<StripReturn.edge cube (n+1)) (c : n≤w) :
    j≤w^8 := by
  have v : j≤(n+2)^6 := by
    unfold StripReturn.edge cube at b;rw [← pow_mul] at b;exact Nat.le_of_lt_succ b
  apply v.trans
  have s := Nat.pow_le_pow_left (by omega : n+2≤2*w) 6
  rw [mul_pow] at s
  apply s.trans
  rw [show 8=6+2 by decide,pow_add,mul_comm]
  exact Nat.mul_le_mul_left _ (by norm_num;nlinarith)

theorem pairs {i x j y : ℕ} (a : Monotone T) (p : x∈low base 0 i)
    (v : y∈lane T (kept K T) i x j) :
    ∃ n, StripReturn.edge cube n≤j ∧ j<StripReturn.edge cube (n+1) ∧
      ∃ k∈Finset.Ico (StripReturn.edge cube n) j, n≤j-k ∧ i≤k ∧
        y%2^(k+1)∈lane T (fast K) i x k ∧
        (∃ m t, run y m=run (y%2^(k+1)) t) ∧
        (96≤n → ∀ m t, m≤j+1+(j-k) → t+(j+1+(j-k)-m)<2^((j-k)/48) →
          run y m≠run (y%2^(k+1)) t) := by
  obtain ⟨d,b,r⟩ := Finset.mem_filter.mp v
  obtain ⟨u,w⟩ := Finset.mem_sdiff.mp d
  obtain ⟨n,l,h,g⟩ := recent (K:=K) (f:=cube) (q:=id) a p
    (Finset.mem_filter.mpr ⟨u,b,r⟩)
  let B := (Finset.Ico (StripReturn.edge cube n) j).filter
    fun k => i≤k ∧ y%2^(k+1)∈lane T (fast K) i x k
  have o : ∃ k∈B, n≤j-k := by
    by_contra! z
    have e : B⊆Finset.Ico (j-n) j := by
      intro k m
      have := z k m
      exact Finset.mem_Ico.mpr ⟨by omega,(Finset.mem_Ico.mp (Finset.mem_filter.mp m).1).2⟩
    have q : n<B.card := g
    have f := Finset.card_le_card e
    rw [Nat.card_Ico] at f;omega
  obtain ⟨k,s,c⟩ := o
  obtain ⟨e,m,t⟩ := Finset.mem_filter.mp s
  have z := (Finset.mem_sdiff.mp (Finset.mem_filter.mp t).1).1
  have f := (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp u).1).1).1
  have cv {j y} (q : y∈DepthPool.pool j) : Converges y :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp q).1).1).2.1.1.2.1
  obtain ⟨M,gm⟩ := cv f
  obtain ⟨N,gn⟩ := cv z
  refine ⟨n,l,h,k,e,c,m,t,⟨M,N,gm.trans gn.symm⟩,?_⟩
  intro q _ _ a0 b0
  exact delay (Finset.mem_range.mp (GuardBloomCost.fitsPool _ f)) (Finset.mem_Ico.mp e).2.le
    (q.trans c) (large q h c) (fun f => w (Finset.mem_union_left _ f)) a0 b0

theorem sufficient (a : Monotone T) {R C : ℝ} (r : 0≤R) (c : 0≤C)
    (v : target K T R) (A w : ℕ)
    (z : ∃ᶠ k in atTop, ∀ h, GuardBloomBands.edge k≤h → h<GuardBloomBands.edge (k+1) →
      ∀ x∈rest (removed K) T h, ∃ t<2^w,
        ForestRatio.score (rest (removed K) T) A (h+w) (x+2^(h+1)*t) (T h) ≤ C) :
    CollatzGoal.FinalBound := by
  apply CollatzGoal.criterion.mp
  intro x p
  by_contra l
  have g := ForestWindowGrid.forced ⟨x,p,l⟩ (ForestFast.paid K) (control K T a r v) A w c
  obtain ⟨k,e,h,m,d,t⟩ := (z.and_eventually g).exists
  obtain ⟨B,D,S,I,J,_,o,y⟩ := t 64 le_rfl (by decide)
  obtain ⟨z0,f0,_⟩ := ForestPredict.avoid o ∅ (by simp)
  obtain ⟨t0,n0,g0⟩ := e h m d z0 (y z0 f0).1
  exact (y z0 f0).2 t0 n0 |>.not_ge g0
#print axioms pairs
#print axioms control
#print axioms sufficient
end
end StripLateAnchor
