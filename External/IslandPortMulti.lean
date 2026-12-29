-- Lean 4.30.0-rc2. A source may skip arbitrary frames. Charge only actual disjoint intervals.
import IslandPortMetric
namespace IslandPortMulti
open IslandRestart IslandPortShear IslandPortLocal Classical
noncomputable section

variable {S : Finset ℕ} {H L m n B : ℕ} {I J : ℕ → ℕ → ℕ} {D : ℕ → ℕ}
def top (I J : ℕ → ℕ → ℕ) (x d : ℕ) := max (I x d) (J x d)
def val (D : ℕ → ℕ) (I J : ℕ → ℕ → ℕ) (x d : ℕ) :=
  skew x (D d) (I x d) (J x d)
def usable (I J : ℕ → ℕ → ℕ) (L x d : ℕ) :=
  L ≤ top I J x d - min (I x d) (J x d)
def good (I J : ℕ → ℕ → ℕ) (L x n : ℕ) :=
  (Finset.range n).filter (usable I J L x)

theorem multi {α : Type*} (s : S ⊆ Finset.range (2^H))
    (p : ∀ x∈S, ∀ d<n, First (D d) x (I x d) ∧ First (D d) (x+1) (J x d) ∧
      top I J x d ≤ H ∧ m+L ≤ top I J x d)
    (order : ∀ x∈S, ∀ d<n, ∀ e<n, d<e → top I J x d + L ≤ top I J x e)
    (count : ∀ x∈S, B ≤ (good I J L x n).card)
    (r : ℕ) (c : ∀ x∈S, x%2^m=r) (mh : m≤H)
    (Y : Finset α) (f : ℕ → α) (u : ∀ x∈S, f x∈Y)
    (a : ∀ x∈S, ∀ y∈S, f x=f y → ∀ d<n, top I J x d=top I J y d →
      usable I J L x d → |val D I J x d-val D I J y d|<1/2^L) :
    S.card*2^(m+B*L)≤Y.card*(H+1)^n*2^H := by
  let g (x : ℕ) (d : Fin n) : Fin (H+1) := ⟨min (top I J x d) H,by omega⟩
  let A := Y ×ˢ (Finset.univ : Finset (Fin n → Fin (H+1)))
  let z x := (f x,g x)
  have h : ∀ x∈S, z x∈A := fun x q => Finset.mem_product.mpr ⟨u x q,Finset.mem_univ _⟩
  rw [show Y.card*(H+1)^n=A.card by simp [A],← smul_eq_mul,← Finset.sum_const,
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
  have same := congrArg Fin.val (congrFun (show g x=g y from congrArg Prod.snd eq) ⟨d,range v⟩)
  change min (top I J x d) H=min (top I J y d) H at same
  rw [min_eq_left U,min_eq_left R] at same
  have E := a x j y k (congrArg Prod.fst eq) d (range v) same (Finset.mem_filter.mp v).2
  have o := (lo t v).2.trans l
  unfold top at l q same
  have w := lastBits M N P Q e o (by omega) (by omega) E
  exact Nat.ModEq.of_dvd (pow_dvd_pow 2 q) (show x ≡ y [MOD 2^max (I x d) (J x d)] from w)
#print axioms multi
end
end IslandPortMulti
