import PlasmaRank
import ShellRankFinite

/-! The shell cutoff k is independent of the fixed slope parameter L. -/
namespace PlasmaRank
open Finset Filter Topology CrossScale ShellSlope RecordShare Q1Retention ShellInput
noncomputable section
variable {x L k : ℕ} {U : Finset ℕ} {D : ℝ}

def Envelope (L : ℕ) (D : ℝ) : Prop :=
  ∀ {x h : ℕ} {U : Finset ℕ}, 0<x → Function.Injective (run x) →
    U ⊆ Q3ShellCount.box h → (∀ z ∈ U, candidate L x z) → (U.card:ℝ) ≤ D*σ^h

def price (L : ℕ) (D : ℝ) : ℝ := 4*NearMix.C*(L:ℝ)^3 * (D*(1-σ/2)⁻¹)

theorem small (d : 0<D) (c : Envelope L D) (p : 0<x) (g : Function.Injective (run x))
    (a : ∀ z ∈ U, candidate L x z) (b : ∀ z ∈ U, z < 2^k) :
    (U.card:ℝ) ≤ D*(2*σ^k) := by
  have u : ∀ h ∈ U.image Nat.log2, h < k := by
    intro h hh
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hh
    have w := (a z hz).1
    exact lt_of_not_ge (fun t => (b z hz).not_ge ((Nat.le_log2 (by omega : z ≠ 0)).mp t))
  have v : 3/2 ≤ σ := by norm_num [σ]
  have q : (∑ h ∈ U.image Nat.log2, σ^h) ≤ 2*σ^k := by
    have i : U.image Nat.log2 ⊆ range k := fun h hh => mem_range.mpr (u h hh)
    have e := one
    apply le_trans (sum_le_sum_of_subset_of_nonneg i (fun _ _ _ => by positivity))
    have t := geom_sum_mul σ k
    nlinarith [show 0 ≤ ∑ h ∈ range k, σ^h by positivity]
  have y : (U.card:ℝ) = ∑ _z ∈ U, (1:ℝ) := by simp
  rw [y,←sum_fiberwise_of_maps_to (g:=Nat.log2) (t:=U.image Nat.log2)
    (fun z hz => mem_image_of_mem _ hz)]
  apply le_trans _ (mul_le_mul_of_nonneg_left q d.le)
  rw [mul_sum]
  apply sum_le_sum
  intro h _
  rw [sum_const,nsmul_eq_mul,mul_one]
  exact c p g (ShellTotal.fiber (h:=h) a) (fun z hz => a z (mem_filter.mp hz).1)

theorem large (d : 0<D) (c : Envelope L D) (p : 0<x) (g : Function.Injective (run x))
    (a : ∀ z ∈ U, candidate L x z) (b : ∀ z ∈ U, 2^k ≤ z) :
    (∑ z ∈ U, 1/(z:ℝ)) ≤ D*(1-σ/2)⁻¹*(σ/2)^k := by
  have u : ∀ h ∈ U.image Nat.log2, k ≤ h := by
    intro h hh
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hh
    have w := (a z hz).1
    exact (Nat.le_log2 (by omega : z ≠ 0)).mpr (b z hz)
  let f (h : ℕ) := h-k
  have i : Set.InjOn f (↑(U.image Nat.log2)) := by
    intro h hh j hj e
    have := u h hh
    have := u j hj
    unfold f at e
    omega
  have v : 0 ≤ σ/2 := by norm_num [σ]
  have l : σ/2 < 1 := by norm_num [σ]
  have q := (summable_geometric_of_lt_one v l).sum_le_tsum ((U.image Nat.log2).image f)
    (fun _ _ => by positivity)
  rw [sum_image i,tsum_geometric_of_lt_one v l] at q
  rw [←sum_fiberwise_of_maps_to (g:=Nat.log2) (t:=U.image Nat.log2)
    (fun z hz => mem_image_of_mem _ hz),mul_right_comm]
  apply le_trans _ (mul_le_mul_of_nonneg_left q (by positivity))
  rw [mul_sum]
  apply sum_le_sum
  intro h hh
  rw [mul_assoc,←pow_add,show k+f h = h from Nat.add_sub_of_le (u h hh)]
  have d := ShellTotal.fiber (h:=h) a
  apply le_trans (b:=∑ _z ∈ U.filter (fun z => Nat.log2 z = h), 1/(2:ℝ)^h)
  · refine sum_le_sum (fun z hz => one_div_le_one_div_of_le (by positivity) ?_)
    exact_mod_cast (mem_Ico.mp (d hz)).1
  rw [sum_const,nsmul_eq_mul]
  apply le_trans (mul_le_mul_of_nonneg_right (c p g d
    (fun z hz => a z (mem_filter.mp hz).1)) (by positivity : (0:ℝ) ≤ 1/2^h))
  rw [div_pow]
  exact le_of_eq (by ring)


def low (x L k : ℕ) : Finset ℕ := by
  classical
  exact (range (2^k)).filter (candidate L x)

def excluded (x L k : ℕ) := (low x L k).image (place x)

theorem card (d : 0<D) (c : Envelope L D) (p : 0<x) (g : Function.Injective (run x)) :
    ((excluded x L k).card:ℝ) ≤ D*(2*σ^k) := by
  classical
  apply le_trans (Nat.cast_le.mpr (card_image_le (f:=place x) (s:=low x L k)))
  apply small d c p g
  · exact fun z hz => (mem_filter.mp hz).2
  exact fun z hz => mem_range.mp (mem_filter.mp hz).1

variable {B : Finset ℕ} {i j : ℕ → ℕ}
theorem skip {b t n : ℕ} (g : Function.Injective (run x))
    (o : b%2=1) (a : enters x b t n) (m : t ∉ excluded x L k) :
    2^k ≤ NearShare.z L b n := by
  classical
  by_contra! e
  have w : NearShare.z L b n ∈ low x L k := by
    unfold low
    exact mem_filter.mpr ⟨mem_range.mpr e,NearShare.candidate L o a⟩
  have y := NearShare.cut L a
  have d : ∃ s, enters x (NearShare.z L b n) (place x (NearShare.z L b n)) s :=
    Classical.epsilon_spec (show ∃ i d, enters x (NearShare.z L b n) i d from ⟨t,_,y⟩)
  exact m (mem_image.mpr ⟨_,w,(unique g d.choose_spec y).1⟩)

theorem tail (l : 0<L) (d : 0<D) (c : Envelope L D) (p : 0<x) (g : Function.Injective (run x))
    (a : ∀ b ∈ B, b%2=1 ∧ enters x b (i b) (j (i b)))
    (m : ∀ b ∈ B, i b ∉ excluded x L k) :
    (∑ b ∈ B, weight b (j (i b)) / b) ≤ price L D * (σ/2)^k := by
  apply (NearShare.share (by omega : 0<L) g a).trans
  conv_rhs => rw [price,mul_assoc]
  have v := NearMix.base_pos.trans_le NearMix.le_C
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply large d c p g
  · intro z hz
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hz
    exact NearShare.candidate L (a b hb).1 (a b hb).2
  intro z hz
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hz
  exact skip g (a b hb).1 (a b hb).2 (m b hb)


open ShellRankLimit (witness)
variable {I : Finset ℕ} {m : ℝ}
theorem pay (l : 0<L) (d : 0<D) (c : Envelope L D) (o : 0<x) (g : Function.Injective (run x))
    (p : 0≤m) (w : witness x I m) (a : 2*(D*(2*σ^k)) ≤ I.card) :
    (I.card:ℝ)*m ≤ 2*(price L D * (σ/2)^k) := by
  classical
  choose! j B u v using w
  let J := I \ excluded x L k
  have h : (I.card:ℝ) ≤ J.card+(D*(2*σ^k)) := by
    have da : I.card ≤ J.card+(excluded x L k).card :=
      (card_le_card (show I ⊆ J ∪ excluded x L k by
        intro i hi
        by_cases s : i ∈ excluded x L k
        · exact mem_union.mpr (.inr s)
        exact mem_union.mpr (.inl (mem_sdiff.mpr ⟨hi,s⟩)))).trans (card_union_le ..)
    exact (Nat.cast_le.mpr da).trans (by
      rw [Nat.cast_add]
      exact add_le_add_right (card d c o g) _)
  have e (i) (hi : i ∈ J) (b) (hb : b ∈ B i) : place x b = i := by
    have t := (u i (mem_sdiff.mp hi).1 b hb).2
    have z : ∃ d, enters x b (place x b) d :=
      Classical.epsilon_spec (show ∃ i d, enters x b i d from ⟨_,_,t⟩)
    exact (unique g z.choose_spec t).1
  have dis : Set.PairwiseDisjoint (↑J : Set ℕ) B := by
    intro i hi k hk ne
    exact disjoint_left.mpr fun b hb ht => ne ((e i hi b hb).symm.trans (e k hk b ht))
  have t : (J.card:ℝ)*m ≤ (price L D * (σ/2)^k) := by
    apply le_trans _ (tail (k:=k) (B:=J.biUnion B) (i:=place x) (j:=j) l d c o g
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


#print axioms small
#print axioms large
#print axioms pay
end
end PlasmaRank
