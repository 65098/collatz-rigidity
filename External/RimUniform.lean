import RimLaw
namespace RimUniform
open Finset Classical CrossScale NetGraph ScaleAtom ScaleJoin RimStay RimRate Filter Topology
noncomputable section
variable {N m t x : ℕ} {P : ℕ → Prop} {A : Finset ℕ}

def group (N m : ℕ) (P : ℕ → Prop) := (range N).filter (stay P N (clock m))
def near (A : Finset ℕ) (N t : ℕ) := A.filter (fun x => ¬safe N t x)

theorem bound (p : 1≤m) (c : closed P m N) (n : 0<N) :
    ((group N m P).card:ℝ) ≤ 2^(5000*m)+2*N*StreamLimit.fare m := by
  have l : group N m P ⊆ (range (2^(N.log2+1))).filter (stay P N (clock m)) :=
    filter_subset_filter _ (range_mono Nat.lt_log2_self.le)
  apply ((Nat.cast_le.mpr (card_le_card l)).trans (initial p c _)).trans
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_right _ (farePos _)
  rw [pow_succ',mul_le_mul_iff_right₀ (by norm_num : (0:ℝ)<2)]
  exact_mod_cast Nat.log2_self_le n.ne'

theorem small {ε : ℝ} (v : 0<ε) :
    ∀ᶠ m in atTop, ∀ᶠ N in atTop, ∀ Q, closed Q m N → ((group N m Q).card:ℝ)/N < ε := by
  filter_upwards [eventually_ge_atTop 1,StreamLimit.decay.eventually_lt_const
    (show 0 < ε/4 by positivity)] with k p q
  have y : Tendsto (fun i : ℕ => (2:ℝ)^(5000*k)/i) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0,y.eventually_lt_const (half_pos v)] with i n t
  intro Q c
  rw [div_lt_iff₀ (by positivity)] at t ⊢
  linarith only [bound p c n,t,mul_lt_mul_of_pos_right q (by positivity : (0:ℝ) < i)]

theorem imageBound (A : Finset ℕ) : A.card ≤ 2*(A.image T).card := by
  apply le_trans _ (card_product (A.image T) (range 2) |>.trans (by rw [card_range,mul_comm])).le
  apply card_le_card_of_injOn fun x => (T x,x%2)
  · exact fun x a => mem_product.mpr ⟨mem_image_of_mem _ a,mem_range.mpr (by dsimp;omega)⟩
  intro x _ y _ e
  obtain ⟨a,b⟩ := Prod.mk.inj e
  unfold T at a;split at a <;> split at a <;> omega

theorem early (u : atom N A) (t : ℕ) : (near A N t).card ≤ 2^t-1 := by
  induction t with
  | zero =>
    have g : near A N 0 = ∅ := by
      apply eq_empty_of_forall_notMem
      intro y v
      obtain ⟨p,a⟩ := mem_filter.mp v
      exact a (by intro i h;rw [show i=0 by omega];exact mem_range.mp (u.1.1 p))
    simp [g]
  | succ t ih =>
    let S := near A N (t+1) \ exits N A
    have f : S.image T ⊆ near A N t := by
      intro y v
      obtain ⟨x,b,rfl⟩ := mem_image.mp v
      obtain ⟨a,c⟩ := Finset.mem_sdiff.mp b
      obtain ⟨l,g⟩ := mem_filter.mp a
      have p := mem_range.mp (u.1.1 l)
      have q : T x < N := lt_of_not_ge fun z => c (mem_filter.mpr ⟨l,z⟩)
      refine mem_filter.mpr ⟨(u.1.2.2.2 _ p q).mpr l,?_⟩
      intro w
      apply g
      intro i h
      cases i with
      | zero => exact p
      | succ i => rw [Nat.add_comm i 1,Clock24.shifted];exact w i (by omega)
    have z : near A N (t+1) ⊆ S ∪ exits N A := by
      intro x a
      by_cases b : x ∈ exits N A
      · exact mem_union_right _ b
      exact mem_union_left _ (Finset.mem_sdiff.mpr ⟨a,b⟩)
    have e := (card_le_card z).trans (card_union_le ..)
    have b := imageBound S
    have g := (card_le_card f).trans ih
    have q := ScaleJoin.one u
    have := Nat.two_pow_pos t
    rw [pow_succ]
    omega

theorem negligible {ε : ℝ} (p : 0<ε) (t : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ A, atom N A → ((near A N t).card:ℝ)/N < ε := by
  have y : Tendsto (fun i : ℕ => (↑(2^t-1:ℕ):ℝ)/i) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [y.eventually_lt_const p] with i a
  exact fun _ u => lt_of_le_of_lt (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (early u t)) (by positivity)) a
#print axioms early
end
end RimUniform
