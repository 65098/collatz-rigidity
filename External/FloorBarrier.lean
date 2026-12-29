import FloorForce

/-! A finite family of lists is charged by a union bound. Missing the
common lower threshold pays the deadline error just once. -/
namespace FloorBarrier
open Finset FloorRestart FloorForce Q3ShellCount GateTest CrossScale Filter
noncomputable section

variable {D : Finset ℕ} {E : ℕ → Finset ℕ} {u : ℕ → ℕ} {h K k b : ℕ}

def valid (D : Finset ℕ) (E : ℕ → Finset ℕ) (u : ℕ → ℕ) : Prop :=
  ∀ k ∈ D, 3≤k ∧ 1≤u k ∧ u k≤k ∧ E k ⊆ Ico (2^(k-1)) (2^k)

def fee (D : Finset ℕ) (E : ℕ → Finset ℕ) (u : ℕ → ℕ) : ℝ :=
  ∑ k ∈ D, (10*cost k (u k) (E k).card + 10*(E k).card/2^k)

theorem split (D : Finset ℕ) (E : ℕ → Finset ℕ) (u : ℕ → ℕ) :
    fee D E u = ∑ k ∈ D, (10*FloorNull.loss (u k) +
      10*(FloorNull.scale (u k)+1)*((E k).card/2^k)) := by
  apply sum_congr rfl
  intro k _
  rw [FloorNull.split]
  ring

def blocked (h : ℕ) (D : Finset ℕ) (E : ℕ → Finset ℕ) :=
  D.biUnion fun k => FloorAll.allHits h k (E k)

theorem union (v : valid D E u) (h : ℕ) : ((blocked h D E).card:ℝ)/2^h ≤ fee D E u := by
  have a : (blocked h D E).card ≤ ∑ k ∈ D, (FloorAll.allHits h k (E k)).card :=
    card_biUnion_le
  apply le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr a) (by positivity : (0:ℝ) ≤ 2^h))
  rw [Nat.cast_sum,Finset.sum_div]
  apply sum_le_sum
  intro k hk
  obtain ⟨r,p,l,w⟩ := v k hk
  have g := bound (u:=u k) 0 l p r w
  have z := (by positivity : 0 ≤ ((hits 0 k (E k)).card:ℝ)/2^0).trans g
  have y := FloorAll.source (c:=cost k (u k) (E k).card + (E k).card/(2:ℝ)^k)
    (by omega : 0<k) w (le_add_of_nonneg_left z)
    (fun j => (bound j l p r w).trans (le_add_of_nonneg_right (by positivity))) h
  exact y.trans_eq (by ring)

def avoided (h : ℕ) (D : Finset ℕ) (E : ℕ → Finset ℕ) := bad h \ blocked h D E

def timely (h K : ℕ) (D : Finset ℕ) (E : ℕ → Finset ℕ) :=
  avoided h D E \ FloorAll.late h K

theorem avoid (a : b ∈ avoided h D E) :
    b ∈ box h ∧ ¬Converges b ∧ ∀ k ∈ D, ¬ first k (E k) b := by
  classical
  obtain ⟨g,n⟩ := mem_sdiff.mp a
  obtain ⟨m,o⟩ := mem_filter.mp (show b ∈ bad h from g)
  exact ⟨m,o,fun k hk q => n (mem_biUnion.mpr ⟨k,hk,mem_filter.mpr ⟨m,q⟩⟩)⟩

theorem cross (l : 0<K) (a : b ∈ timely h K D E) (m : k ∈ D) (r : K≤k) (t : k≤h) :
    b ∈ box h ∧ ¬Converges b ∧ ∃ j ≤ 10*h+18,
      (∀ i<j, 2^k ≤ run b i) ∧ run b j ∈ Ico (2^(k-1)) (2^k) ∧
      run b j ∉ E k ∧ ¬Converges (run b j) := by
  classical
  obtain ⟨g,n⟩ := mem_sdiff.mp a
  apply FloorForce.cross (l.trans_le r) t
  refine mem_sdiff.mpr ⟨(mem_sdiff.mp g).1,?_⟩
  intro d
  rcases mem_union.mp d with f|f
  · obtain ⟨e,q⟩ := mem_filter.mp (show b ∈ FloorAll.late h k from f)
    exact n (mem_filter.mpr ⟨e,fun i hi =>
      (Nat.pow_le_pow_right (by decide : 0<2) r).trans (q i hi)⟩)
  exact (mem_sdiff.mp g).2 (mem_biUnion.mpr ⟨k,m,f⟩)

theorem deduct (A B : Finset ℕ) (h : ℕ) :
    (A.card:ℝ)/2^h ≤ ((A \ B).card:ℝ)/2^h + (B.card:ℝ)/2^h := by
  rw [←add_div,←Nat.cast_add]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply le_trans _ (card_union_le ..)
  apply card_le_card
  intro z hz
  by_cases m : z ∈ B
  · exact mem_union.mpr (.inr m)
  exact mem_union.mpr (.inl (mem_sdiff.mpr ⟨hz,m⟩))

theorem force (a : ∃ x, 0<x ∧ ¬Converges x) :
    ∃ δ : ℝ, 0<δ ∧ ∀ᶠ h : ℕ in atTop,
      ∀ D E u, valid D E u → fee D E u < δ →
        δ < ((avoided h D E).card:ℝ)/2^h := by
  obtain ⟨c,p,v⟩ := lower a
  refine ⟨c,p,?_⟩
  filter_upwards [v] with h hh
  intro D E u q f
  have d := deduct (bad h) (blocked h D E) h
  unfold avoided
  linarith only [hh,p,d,(union q h).trans_lt f]

theorem prompt (a : ∃ x, 0<x ∧ ¬Converges x) :
    ∃ δ : ℝ, 0<δ ∧ ∃ J : ℕ, 3≤J ∧ ∀ K ≥ J, ∀ h ≥ K,
      ∀ D E u, valid D E u → fee D E u < δ →
        δ < ((timely h K D E).card:ℝ)/2^h := by
  obtain ⟨c,p,v⟩ := lower a
  obtain ⟨J,g⟩ := eventually_atTop.1 (v.and (FloorAll.fee_limit.eventually (gt_mem_nhds p)))
  refine ⟨c,p,J+3,by omega,?_⟩
  intro K l h t D E u q f
  have d := deduct (bad h) (blocked h D E) h
  have e := deduct (avoided h D E) (FloorAll.late h K) h
  have b := (FloorAll.deadline (by omega : 3≤K) h).trans_lt (g K (by omega)).2
  unfold timely avoided
  unfold avoided at e
  linarith only [(g h (by omega)).1,d,e,b,(union q h).trans_lt f]

#print axioms split
#print axioms union
#print axioms avoid
#print axioms cross
#print axioms force
#print axioms prompt
end
end FloorBarrier
