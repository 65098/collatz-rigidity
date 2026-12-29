import ShellRankLimit

namespace ShellRankLimit
open Finset Filter Topology CrossScale ShellInput Q1Retention RecordShare
noncomputable section

variable {L x : ℕ} {I : Finset ℕ} {m ε : ℝ}

def witness (x : ℕ) (I : Finset ℕ) (m : ℝ) : Prop :=
  ∀ i ∈ I, ∃ j : ℕ, ∃ B : Finset ℕ, (∀ b ∈ B, b%2=1 ∧ enters x b i j) ∧
    m ≤ ∑ b ∈ B, weight b j / (b:ℝ)

theorem pay (l : 64≤L) (o : 0<x) (g : Function.Injective (run x))
    (p : 0≤m) (w : witness x I m) (a : 2*count L ≤ I.card) :
    (I.card:ℝ)*m ≤ 2*cost L := by
  classical
  choose! j B u v using w
  let J := I \ bad x L
  have h : (I.card:ℝ) ≤ J.card+count L := by
    have d : I.card ≤ J.card+(bad x L).card :=
      (card_le_card (show I ⊆ J ∪ bad x L by
        intro i hi
        by_cases s : i ∈ bad x L
        · exact mem_union.mpr (.inr s)
        exact mem_union.mpr (.inl (mem_sdiff.mpr ⟨hi,s⟩)))).trans (card_union_le ..)
    exact (Nat.cast_le.mpr d).trans (by
      rw [Nat.cast_add]
      exact add_le_add_right (ShellInput.card (by omega : 0<L) o g) _)
  have e (i) (hi : i ∈ J) (b) (hb : b ∈ B i) : place x b = i := by
    have t := (u i (mem_sdiff.mp hi).1 b hb).2
    have z : ∃ d, enters x b (place x b) d :=
      Classical.epsilon_spec (show ∃ i d, enters x b i d from ⟨_,_,t⟩)
    exact (unique g z.choose_spec t).1
  have dis : Set.PairwiseDisjoint (↑J : Set ℕ) B := by
    intro i hi k hk ne
    exact disjoint_left.mpr fun b hb ht => ne ((e i hi b hb).symm.trans (e k hk b ht))
  have t : (J.card:ℝ)*m ≤ cost L := by
    apply le_trans _ (ShellInput.tail (B:=J.biUnion B) (i:=place x) (j:=j) l o g
      (by
        intro b hb
        obtain ⟨i,hi,a⟩ := mem_biUnion.mp hb
        rw [e i hi b a]
        exact u i (mem_sdiff.mp hi).1 b a)
      (by
        intro b hb
        obtain ⟨i,hi,a⟩ := mem_biUnion.mp hb
        rw [e i hi b a]
        exact (mem_sdiff.mp hi).2))
    rw [sum_biUnion dis,←nsmul_eq_mul,←sum_const]
    apply sum_le_sum
    intro i hi
    apply (v i (mem_sdiff.mp hi).1).trans_eq
    exact sum_congr rfl fun b hb => by rw [e i hi b hb]
  have d := mul_le_mul_of_nonneg_right (show (I.card:ℝ) ≤ 2*J.card by linarith) p
  rw [mul_assoc] at d
  exact d.trans (by gcongr)

theorem finite (e : 0<ε) :
    ∃ N : ℕ, ∀ {x : ℕ} {I : Finset ℕ} {m : ℝ}, N≤I.card → 0<x →
      Function.Injective (run x) → 0≤m → witness x I m →
      (I.card:ℝ)^20*m^19 < ε := by
  obtain ⟨M,d⟩ := eventually_atTop.mp (decay.eventually (gt_mem_nhds e))
  obtain ⟨N,y⟩ := exists_nat_gt (2*count (M+64))
  refine ⟨N,?_⟩
  intro x I m t o g p w
  obtain ⟨L,l,a,b⟩ := bracket (y.le.trans (Nat.cast_le.mpr t))
  have v := pay (by omega : 64≤L) o g p w a
  apply lt_of_le_of_lt _ (d L (by omega))
  have r := ShellSharp.rate_pos
  rw [major,show (I.card:ℝ)^20*m^19 = I.card*((I.card:ℝ)*m)^19 by
    rw [mul_pow,←mul_assoc,←pow_succ']]
  exact mul_le_mul b.le (pow_le_pow_left₀ (by positivity) v _) (by positivity)
    (by unfold count; positivity)

theorem finiteLimit (x : ℕ → ℕ) (I : ℕ → Finset ℕ) (m : ℕ → ℝ)
    (r : Tendsto (fun n => (I n).card) atTop atTop)
    (o : ∀ n, 0<x n) (g : ∀ n, Function.Injective (run (x n)))
    (p : ∀ n, 0≤m n) (w : ∀ n, witness (x n) (I n) (m n)) :
    Tendsto (fun n => ((I n).card:ℝ)^20*(m n)^19) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε e
  obtain ⟨N,t⟩ := finite e
  filter_upwards [r.eventually (eventually_ge_atTop N)] with n a
  have := p n
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)]
  exact t a (o n) (g n) (p n) (w n)

#print axioms pay
#print axioms finite
#print axioms finiteLimit
end
end ShellRankLimit
