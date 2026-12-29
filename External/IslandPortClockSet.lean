-- Lean 4.30.0-rc2. A clock schedule is determined by the occupied times.
import IslandPortMulti
namespace IslandPortClockSet
open IslandPortMulti IslandRestart IslandPortShear IslandPortLocal Classical
noncomputable section
variable {S : Finset ℕ} {H L m n B : ℕ} {I J : ℕ → ℕ → ℕ} {D : ℕ → ℕ}
def Rising (n : ℕ) (a : ℕ → ℕ) := ∀ i<n, ∀ j<n, i<j → a i<a j

theorem decode {a b : ℕ → ℕ} (p : Rising n a) (q : Rising n b)
    (e : (Finset.range n).image a=(Finset.range n).image b) (d : ℕ) (l : d<n) :
    a d=b d := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    obtain ⟨i,r,u⟩ := Finset.mem_image.mp (e ▸ (Finset.mem_image_of_mem a
      (Finset.mem_range.mpr l)) : a d ∈ (Finset.range n).image b)
    obtain ⟨j,t,v⟩ := Finset.mem_image.mp (e.symm ▸ (Finset.mem_image_of_mem b
      (Finset.mem_range.mpr l)) : b d ∈ (Finset.range n).image a)
    have R := Finset.mem_range.mp r
    have T := Finset.mem_range.mp t
    rcases lt_trichotomy i d with h|h|h
    · have := ih i h R;have := p i R d l h;omega
    · subst i;omega
    have := q d l i R h
    rcases lt_trichotomy j d with k|k|k
    · have := ih j k T;have := q j T d l k;omega
    · subst j;omega
    have := p d l j T k;omega

theorem multi {α : Type*} (positive : 0<L) (s : S ⊆ Finset.range (2^H))
    (p : ∀ x∈S, ∀ d<n, First (D d) x (I x d) ∧ First (D d) (x+1) (J x d) ∧
      top I J x d ≤ H ∧ m+L ≤ top I J x d)
    (order : ∀ x∈S, ∀ d<n, ∀ e<n, d<e → top I J x d + L ≤ top I J x e)
    (count : ∀ x∈S, B ≤ (good I J L x n).card)
    (r : ℕ) (c : ∀ x∈S, x%2^m=r) (mh : m≤H)
    (Y : Finset α) (f : ℕ → α) (u : ∀ x∈S, f x∈Y)
    (a : ∀ x∈S, ∀ y∈S, f x=f y → ∀ d<n, top I J x d=top I J y d →
      usable I J L x d → |val D I J x d-val D I J y d|<1/2^L) :
    S.card*2^(m+B*L)≤Y.card*(H+1).choose n*2^H := by
  have strict (x : ℕ) (q : x∈S) : Rising n (top I J x) := by
    intro i h j t b
    have := order x q i h j t b
    omega
  let g x := (Finset.range n).image (top I J x)
  let A := Y ×ˢ (Finset.range (H+1)).powersetCard n
  let z x := (f x,g x)
  have h : ∀ x∈S, z x∈A := by
    intro x t
    refine Finset.mem_product.mpr ⟨u x t,Finset.mem_powersetCard.mpr ⟨?_,?_⟩⟩
    · intro y v
      obtain ⟨i,b,rfl⟩ := Finset.mem_image.mp v
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (p x t i (Finset.mem_range.mp b)).2.2.1)
    · change (g x).card=n
      unfold g
      rw [Finset.card_image_iff.mpr,Finset.card_range]
      intro i hi j hj e
      have a := Finset.mem_range.mp hi
      have b := Finset.mem_range.mp hj
      rcases lt_trichotomy i j with l|l|l
      · exact False.elim ((strict x t i a j b l).ne e)
      · exact l
      exact False.elim ((strict x t j b i a l).ne e.symm)
  rw [show Y.card*(H+1).choose n=A.card by simp [A],← smul_eq_mul,← Finset.sum_const,
    ← Finset.sum_fiberwise_of_maps_to (g:=z) (t:=A) h (fun _ => (2:ℕ)^(m+B*L)),← smul_eq_mul]
  apply Finset.sum_le_card_nsmul
  intro label _
  let T := S.filter fun x => z x=label
  let W (x d : ℕ) := Finset.Ico (top I J x d-L) (top I J x d)
  let F (x : ℕ) := Finset.range m ∪ (good I J L x n).biUnion (W x)
  have sub : T ⊆ S := Finset.filter_subset _ _
  have range {x d : ℕ} (w : d∈good I J L x n) : d<n :=
    Finset.mem_range.mp (Finset.mem_filter.mp w).1
  have lo {x d : ℕ} (t : x∈T) (w : d∈good I J L x n) :
      m+L ≤ top I J x d ∧ min (I x d) (J x d) ≤ top I J x d-L := by
    have b := (p x (sub t) d (range w)).2.2.2
    have q : L≤top I J x d-min (I x d) (J x d) := (Finset.mem_filter.mp w).2
    unfold top at *;omega
  have free : ∀ x∈T, F x ⊆ Finset.range H := by
    intro x t i e
    rcases Finset.mem_union.mp e with b|b
    · exact Finset.range_mono mh b
    obtain ⟨d,w,v⟩ := Finset.mem_biUnion.mp b
    exact Finset.mem_range.mpr ((Finset.mem_Ico.mp v).2.trans_le (p x (sub t) d (range w)).2.2.1)
  apply le_trans _ (PathBudget.bound (sub.trans s) free ?_)
  · apply Finset.sum_le_sum
    intro x t
    apply Nat.pow_le_pow_right (by decide)
    have dis : Disjoint (Finset.range m) ((good I J L x n).biUnion (W x)) := by
      apply Finset.disjoint_left.mpr
      intro i k a
      obtain ⟨d,w,v⟩ := Finset.mem_biUnion.mp a
      have := lo t w
      have := Finset.mem_Ico.mp v
      have := Finset.mem_range.mp k
      omega
    unfold F
    rw [Finset.card_union_of_disjoint dis,Finset.card_range,Finset.card_biUnion]
    · apply Nat.add_le_add_left
      apply (Nat.mul_le_mul_right L (count x (sub t))).trans
      rw [← smul_eq_mul,← Finset.sum_const]
      apply Finset.sum_le_sum
      intro d w
      have := lo t w
      unfold W;rw [Nat.card_Ico];omega
    intro d w e v ne
    apply Finset.disjoint_left.mpr
    intro i j k
    have := Finset.mem_Ico.mp j
    have := Finset.mem_Ico.mp k
    rcases lt_or_gt_of_ne ne with b|b
    · have := order x (sub t) d (range w) e (range v) b;omega
    have := order x (sub t) e (range v) d (range w) b;omega
  intro x t i w y b e
  have j := sub t
  have k := sub b
  rcases Finset.mem_union.mp w with m'|o
  · exact Nat.ModEq.of_dvd (pow_dvd_pow 2 (Finset.mem_range.mp m' : i+1≤m))
      (show x ≡ y [MOD 2^m] from (c x j).trans (c y k).symm)
  obtain ⟨d,v,V⟩ := Finset.mem_biUnion.mp o
  obtain ⟨l,q⟩ := Finset.mem_Ico.mp V
  obtain ⟨M,N,U,_⟩ := p x j d (range v)
  obtain ⟨P,Q,R,_⟩ := p y k d (range v)
  have eq : z x=z y := (Finset.mem_filter.mp t).2.trans (Finset.mem_filter.mp b).2.symm
  have same := decode (strict x j) (strict y k) (congrArg Prod.snd eq) d (range v)
  have E := a x j y k (congrArg Prod.fst eq) d (range v) same (Finset.mem_filter.mp v).2
  have o := (lo t v).2.trans l
  unfold top at l q same
  have w := lastBits M N P Q e o (by omega) (by omega) E
  exact Nat.ModEq.of_dvd (pow_dvd_pow 2 q) (show x ≡ y [MOD 2^max (I x d) (J x d)] from w)
#print axioms multi
end
end IslandPortClockSet
