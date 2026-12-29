import RimStay
namespace RimRate
open Finset Classical CrossScale Clock24 StreamClock StreamPush StreamEntry StreamRare
open IslandPortRatioFutureTail StreamTransfer RimStay SyracuseSmooth
noncomputable section
variable {P : ℕ → Prop} {m d N : ℕ}

def clock (m : ℕ) := 2020*m

theorem count (a : 20*m≤d) (c : closed P m N) :
    (starts (stay P N (clock m)) d).card ≤ (bad (d+1) (20*m) (2^(4*m))).card +
      ∑ y ∈ box (stay P N (2000*m)) (low d m) (high d m), loads d m y := by
  let B := box (stay P N (2000*m)) (low d m) (high d m)
  let G := fun y => (range (20*m+1)).biUnion fun t => fiber d m t y
  have l : starts (stay P N (clock m)) d ⊆ bad (d+1) (20*m) (2^(4*m)) ∪ B.biUnion G := by
    intro x u
    by_cases h : x ∈ bad (d+1) (20*m) (2^(4*m))
    · exact mem_union_left _ h
    obtain ⟨v,e⟩ := mem_filter.mp u
    obtain ⟨i,w,q⟩ := StreamEntry.clock (early v h)
    have j : run x i ∈ B := mem_filter.mpr ⟨mem_Ico.mpr (span v w a),
      RimStay.persist c e (by unfold clock;omega)⟩
    exact mem_union_right _ (mem_biUnion.mpr ⟨_,j,mem_biUnion.mpr
      ⟨i,mem_range.mpr (by omega),mem_filter.mpr ⟨v,q,rfl⟩⟩⟩)
  apply ((card_le_card l).trans (card_union_le ..)).trans
  exact Nat.add_le_add_left (card_biUnion_le.trans (sum_le_sum (fun _ _ => card_biUnion_le))) _

theorem block (p : 1≤m) (a : 5000*m ≤ d) (n : 2^d ≤ N) (c : closed P m N) :
    ((starts (stay P N (clock m)) d).card:ℝ)/2^d ≤ StreamLimit.fare m := by
  let B := box (stay P N (2000*m)) (low d m) (high d m)
  have q : 20*m≤d := by omega
  have v : ((starts (stay P N (clock m)) d).card:ℝ)/2^d ≤
      4/16^m + 8*∑ y ∈ B, localMass m y := by
    have w := count q c
    apply (div_le_div_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr w) (by positivity : (0:ℝ)≤2^d)).trans
    rw [Nat.cast_add,add_div,Nat.cast_sum,sum_div,mul_sum]
    apply add_le_add (frac d m (cost (d+1) (20*m) (2^(4*m)) (by omega) (Nat.two_pow_pos _)))
    exact sum_le_sum fun y u => StreamEntry.price q
      ((Nat.two_pow_pos _).trans_le (mem_Ico.mp (mem_filter.mp u).1).1)
  have u := localBound (d:=d) p a (S:=B) (filter_subset ..)
  have r := massBound p a n c
  have z := StreamLimit.bound p
  have y : 0 ≤ StreamCost.tail m := tsum_nonneg fun _ => by
    unfold StreamCost.price err C;positivity
  have f : 0 ≤ err m := by unfold err C;positivity
  have g : 0 ≤ costAll m := by unfold costAll loss;positivity
  unfold error at z
  linarith only [u,r,v,z,show 0 ≤ (4:ℝ)/16^m by positivity,g,f,
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) y,mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) f]

theorem farePos (m : ℕ) : 0 ≤ StreamLimit.fare m := by
  unfold StreamLimit.fare
  exact mul_nonneg (by norm_num) (tsum_nonneg fun _ => by
    unfold StreamLimit.moment StreamCost.price err C;positivity)

theorem initial (p : 1≤m) (c : closed P m N) (d : ℕ) :
    (((range (2^d)).filter (stay P N (clock m))).card:ℝ) ≤
      2^(5000*m) + 2^d*StreamLimit.fare m := by
  let Q := stay P N (clock m)
  have f := farePos m
  induction d with
  | zero =>
    have j := card_filter_le (range (2^0)) Q
    rw [card_range,pow_zero] at j
    have y : (↑((range (2^0)).filter Q).card:ℝ) ≤ 1 := by exact_mod_cast j
    exact y.trans ((one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)).trans
      (le_add_of_nonneg_right (by positivity)))
  | succ d ih =>
    by_cases h : 5000*m ≤ d
    · have e : (range (2^(d+1))).filter Q ⊆ (range (2^d)).filter Q ∪ starts Q d := by
        intro x a
        obtain ⟨l,v⟩ := mem_filter.mp a
        by_cases w : x < 2^d
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr w,v⟩)
        exact mem_union_right _ (mem_filter.mpr ⟨mem_Ico.mpr ⟨le_of_not_gt w,mem_range.mp l⟩,v⟩)
      have y : ((starts Q d).card:ℝ) ≤ StreamLimit.fare m*2^d := by
        by_cases n : 2^d ≤ N
        · exact (div_le_iff₀ (by positivity)).mp (block p h n c)
        have r : starts Q d = ∅ := by
          apply eq_empty_of_forall_notMem
          intro x v
          obtain ⟨u,q⟩ := mem_filter.mp v
          have l : x<N := q.2 0 (Nat.zero_le _)
          exact n ((mem_Ico.mp u).1.trans l.le)
        rw [r,card_empty,Nat.cast_zero];positivity
      have z : (((range (2^(d+1))).filter Q).card:ℝ) ≤
          ((range (2^d)).filter Q).card + ((starts Q d).card:ℝ) := by
        exact_mod_cast (card_le_card e).trans (card_union_le ..)
      rw [pow_succ (2:ℝ) d]
      linarith only [ih,y,z]
    have l : ((range (2^(d+1))).filter Q).card ≤ 2^(5000*m) :=
      (card_filter_le ..).trans ((card_range _).le.trans (Nat.pow_le_pow_right (by decide) (by omega)))
    exact (show (↑((range (2^(d+1))).filter Q).card:ℝ) ≤ 2^(5000*m) by exact_mod_cast l).trans
      (le_add_of_nonneg_right (by positivity))
#print axioms initial
end
end RimRate
