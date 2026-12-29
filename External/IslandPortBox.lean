-- Lean 4.30.0-rc2. Remove the known prefix and the mandatory clock gaps.
import IslandPortReuseCost
namespace IslandPortBox
open IslandPortMulti IslandPortClockSet IslandPortLocal IslandRestart Classical
noncomputable section
variable {S : Finset ℕ} {H L m n B : ℕ} {I J : ℕ → ℕ → ℕ} {D : ℕ → ℕ}

def spare (m L : ℕ) (a : ℕ → ℕ) (i : ℕ) := a i - (m+L+i*(L-1))
theorem pack {a : ℕ → ℕ} (l : 0<L)
    (p : ∀ i<n, m+L≤a i ∧ a i≤H)
    (s : ∀ i<n, ∀ j<n, i<j → a i+L≤a j) :
    Rising n (spare m L a) ∧ ∀ i<n,
      m+L+i*(L-1)≤a i ∧ spare m L a i<H-m-n*(L-1) := by
  have lo (i) (e : i<n) : m+L+i*L≤a i := by
    induction i with
    | zero => simpa using (p 0 e).1
    | succ i ih =>
      rw [Nat.succ_mul]
      have := s i (by omega) _ e (by omega)
      have := ih (by omega);omega
  have hi (i d : ℕ) (e : i+d<n) : a i+d*L≤H := by
    induction d with
    | zero => simpa using (p i (by omega)).2
    | succ d ih =>
      have u (t) (w : i+t<n) : a i+t*L≤a (i+t) := by
        induction t with
        | zero => simp
        | succ t ih =>
          have := s (i+t) (by omega) _ w (by omega)
          rw [Nat.succ_mul];have := ih (by omega);omega
      exact (u _ e).trans (p _ e).2
  have k (i) (e : i<n) : m+L+i*(L-1)≤a i := by
    have := Nat.mul_le_mul_left i (Nat.sub_le L 1)
    have := lo i e;omega
  constructor
  · intro i b j c e
    induction j,e using Nat.le_induction with
    | base =>
      have := s i b _ c (by omega)
      have := k i b
      unfold spare;rw [Nat.succ_mul];omega
    | succ j h ih =>
      have := s j (by omega) _ c (by omega)
      have f := ih (by omega)
      unfold spare at *
      rw [Nat.succ_mul];omega
  intro i e
  refine ⟨k i e,?_⟩
  have v := hi i (n-(i+1)) (by omega)
  have r := k i e
  have w : n*(L-1)=i*(L-1)+(L-1)+(n-(i+1))*(L-1) := by
    rw [← Nat.succ_mul,← Nat.add_mul,Nat.add_sub_of_le e]
  have := Nat.mul_le_mul_left (n-(i+1)) (Nat.sub_le L 1)
  unfold spare;omega
theorem compressed {α : Type*} (positive : 0<L) (s : S ⊆ Finset.range (2^H))
    (p : ∀ x∈S, ∀ d<n, First (D d) x (I x d) ∧ First (D d) (x+1) (J x d) ∧
      top I J x d ≤ H ∧ m+L ≤ top I J x d)
    (order : ∀ x∈S, ∀ d<n, ∀ e<n, d<e → top I J x d + L ≤ top I J x e)
    (count : ∀ x∈S, B ≤ (good I J L x n).card)
    (r : ℕ) (c : ∀ x∈S, x%2^m=r) (mh : m≤H)
    (Y : Finset α) (f : ℕ → α) (u : ∀ x∈S, f x∈Y)
    (a : ∀ x∈S, ∀ y∈S, f x=f y → ∀ d<n, top I J x d=top I J y d →
      usable I J L x d → |val D I J x d-val D I J y d|<1/2^L) :
    S.card*2^(m+B*L)≤Y.card*(H-m-n*(L-1)).choose n*2^H := by
  have data (x : ℕ) (t : x∈S) :=
    pack (n:=n) (a:=top I J x) (m:=m) (H:=H) positive
      (fun i q => ⟨(p x t i q).2.2.2,(p x t i q).2.2.1⟩) (order x t)
  let g x := (Finset.range n).image (spare m L (top I J x))
  let A := Y ×ˢ (Finset.range (H-m-n*(L-1))).powersetCard n
  let z x := (f x,g x)
  have h : ∀ x∈S, z x∈A := by
    intro x t
    refine Finset.mem_product.mpr ⟨u x t,Finset.mem_powersetCard.mpr ⟨?_,?_⟩⟩
    · intro y v
      obtain ⟨i,b,rfl⟩ := Finset.mem_image.mp v
      exact Finset.mem_range.mpr ((data x t).2 i (Finset.mem_range.mp b)).2
    · change (g x).card=n
      unfold g
      rw [Finset.card_image_iff.mpr,Finset.card_range]
      intro i hi j hj e
      have a := Finset.mem_range.mp hi
      have b := Finset.mem_range.mp hj
      rcases lt_trichotomy i j with l|l|l
      · exact False.elim (((data x t).1 i a j b l).ne e)
      · exact l
      exact False.elim (((data x t).1 j b i a l).ne e.symm)
  rw [show Y.card*(H-m-n*(L-1)).choose n=A.card by simp [A],← smul_eq_mul,← Finset.sum_const,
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
  have f1 := decode (data x j).1 (data y k).1 (congrArg Prod.snd eq) d (range v)
  have f2 := ((data x j).2 d (range v)).1
  have f3 := ((data y k).2 d (range v)).1
  have same : top I J x d=top I J y d := by unfold spare at f1;omega
  have E := a x j y k (congrArg Prod.fst eq) d (range v) same (Finset.mem_filter.mp v).2
  have o := (lo t v).2.trans l
  unfold top at l q same
  have w := lastBits M N P Q e o (by omega) (by omega) E
  exact Nat.ModEq.of_dvd (pow_dvd_pow 2 q) (show x ≡ y [MOD 2^max (I x d) (J x d)] from w)
#print axioms compressed
end
end IslandPortBox
