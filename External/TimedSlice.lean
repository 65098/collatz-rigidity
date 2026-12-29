import TimedStock
namespace TimedSlice
open Finset Classical CrossScale StreamClock StreamRare StreamEntry StreamPush
open StreamTransfer IslandPortRatioFutureTail TimedPush TimedStock Filter Topology
noncomputable section
variable {d m j B R : ℕ}

theorem bill (a : 20*m≤d) (v : 20*m+budget d m R ≤ j) (B : ℕ) :
    (starts (avoids B j) d).card ≤ (bad (d+1) (20*m) (2^(4*m))).card +
      ∑ y ∈ box (avoids B (budget d m R)) (low d m) (high d m), loads d m y := by
  let A := box (avoids B (budget d m R)) (low d m) (high d m)
  let F := fun y => (range (20*m+1)).biUnion fun t => fiber d m t y
  have l : starts (avoids B j) d ⊆ bad (d+1) (20*m) (2^(4*m)) ∪ A.biUnion F := by
    intro x u
    by_cases h : x ∈ bad (d+1) (20*m) (2^(4*m))
    · exact mem_union_left _ h
    obtain ⟨r,e⟩ := mem_filter.mp u
    obtain ⟨i,w,q⟩ := clock (early r h)
    have b : run x i ∈ A := mem_filter.mpr ⟨mem_Ico.mpr (span r w a),TimedPush.shift e (by omega)⟩
    exact mem_union_right _ (mem_biUnion.mpr ⟨_,b,mem_biUnion.mpr
      ⟨i,mem_range.mpr (by omega),mem_filter.mpr ⟨r,q,rfl⟩⟩⟩)
  apply ((card_le_card l).trans (card_union_le ..)).trans
  exact Nat.add_le_add_left (card_biUnion_le.trans (sum_le_sum (fun _ _ => card_biUnion_le))) _

theorem plain (a : 20*m≤d) (v : 20*m+budget d m R ≤ j) (B : ℕ) :
    ((starts (avoids B j) d).card:ℝ)/2^d ≤ 4/16^m +
      8*∑ y ∈ box (avoids B (budget d m R)) (low d m) (high d m), localMass m y := by
  apply (div_le_div_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr (bill a v B))
    (by positivity : (0:ℝ)≤2^d)).trans
  rw [Nat.cast_add,add_div,Nat.cast_sum,sum_div,mul_sum]
  apply add_le_add (frac d m (cost (d+1) (20*m) (2^(4*m)) (by omega) (Nat.two_pow_pos _)))
  exact sum_le_sum fun y u => StreamEntry.price a
    ((Nat.two_pow_pos _).trans_le (mem_Ico.mp (mem_filter.mp u).1).1)

theorem bound (q : 2 ≤ m) (p : 2^(4*m) ≤ B) (a : 5000*m ≤ d) (r : 0<R)
    (v : 20*m+budget d m R ≤ j) :
    ((starts (avoids B j) d).card:ℝ)/2^d ≤ StreamLimit.fare m/3 + 8*(C/R) := by
  have f := plain (by omega : 20*m≤d) v B
  have u := localBound (d:=d) (by omega : 1≤m) a
    (S:=box (avoids B (budget d m R)) (low d m) (high d m)) (filter_subset ..)
  have g := slice q p a r
  unfold bandMass at g
  have h := StreamLimit.bound (by omega : 1≤m)
  unfold error at h
  have e : 0 ≤ (m:ℝ)*SyracuseSmooth.err m := by unfold SyracuseSmooth.err SyracuseSmooth.C;positivity
  linarith only [f,u,g,h,e]

theorem choose (c : ℕ) :
    ∃ m R : ℕ, 2 ≤ m ∧ 0<R ∧ ∀ d j B, 5000*m ≤ d → 20*m+budget d m R ≤ j →
      2^(4*m) ≤ B → (c+1)*(starts (avoids B j) d).card < 2^d := by
  let ε : ℝ := 1/((c:ℝ)+1)
  have p : 0<ε := by unfold ε;positivity
  obtain ⟨m,q,w⟩ := ((eventually_ge_atTop (2:ℕ)).and
    (StreamLimit.decay.eventually (gt_mem_nhds p))).exists
  change StreamLimit.fare m < ε at w
  have y : Tendsto (fun R : ℕ => C/(R:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  obtain ⟨R,r,g⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (y.eventually (gt_mem_nhds (by positivity : 0 < ε/16)))).exists
  change C/R < ε/16 at g
  refine ⟨m,R,q,r,?_⟩
  intro d j B a v l
  apply StreamScale.scaled (Nat.two_pow_pos d)
  rw [Nat.cast_pow,Nat.cast_ofNat]
  exact (bound q l a r v).trans_lt (show StreamLimit.fare m/3 + 8*(C/R) < ε by linarith only [p,w,g])
#print axioms choose
end
end TimedSlice
