-- Lean 4.30.0-rc2. A finite relative excess in a block of return delays.
import GuardRatioGrid
namespace GuardRatioBlock
open GuardRatioHigh GuardRatioGrid GuardBloomBands GateTest Filter IslandPortSubgrid Classical
noncomputable section

def slab (A i x k : ℕ) := (Finset.Ico (i+4^k) (i+4^(k+1))).filter
  (fun j => i+A*(gap i x+1)≤j)
def amount (A i x k : ℕ) : ℝ := ∑ j∈slab A i x k, share (gap i x).sqrt i x j
def RichBlock (A w h x : ℕ) (b : ℕ → ℝ) :=
  ∀ r<2^w, ∃ k, 2^k*b k<amount A (h+w) (x+2^(h+1)*r) k

theorem price (A i x k : ℕ) :
    score A i x (i+4^(k+1)) ≤ score A i x (i+4^k)+amount A i x k/2^k := by
  have l : i+4^k≤ i+4^(k+1) := Nat.add_le_add_left
    (Nat.pow_le_pow_right (by decide) (Nat.le_succ k)) _
  have e : Finset.range (i+4^(k+1))=Finset.range (i+4^k) ∪ Finset.Ico (i+4^k) (i+4^(k+1)) :=
    by ext j;simp only [Finset.mem_range,Finset.mem_union,Finset.mem_Ico];omega
  have z : Disjoint (Finset.range (i+4^k)) (Finset.Ico (i+4^k) (i+4^(k+1))) := by
    exact Finset.disjoint_left.mpr fun _ a t => (Finset.mem_range.mp a).not_ge (Finset.mem_Ico.mp t).1
  unfold score tail amount slab
  rw [e,Finset.filter_union,Finset.sum_union (Disjoint.mono (Finset.filter_subset _ _)
    (Finset.filter_subset _ _) z),Finset.sum_div]
  apply add_le_add le_rfl
  apply Finset.sum_le_sum
  intro j m
  have u := (Finset.mem_Ico.mp (Finset.mem_filter.mp m).1).1
  have q : 2^k≤(j-i).sqrt := by
    apply Nat.le_sqrt.mpr
    rw [← pow_two,← pow_mul,mul_comm k,pow_mul]
    exact Nat.le_sub_of_add_le' u
  have f : (2:ℝ)^k≤(j-i).sqrt := by exact_mod_cast q
  exact div_le_div_of_nonneg_left (by unfold share;positivity) (by positivity) (by linarith)

theorem find {A i x : ℕ} (a : 0<A) {b : ℕ → ℝ} (s : Summable b) (v : ∀ k, 0≤b k)
    {J : ℕ} (e : (∑' k, b k)<score A i x J) :
    ∃ k, 2^k*b k<amount A i x k := by
  by_contra! f
  have z (m : ℕ) : score A i x (i+4^m)≤∑ k∈Finset.range m,b k := by
    induction m with
    | zero =>
      have t : 0<A*(gap i x+1) := Nat.mul_pos a (Nat.succ_pos _)
      have r : (Finset.range (i+4^0)).filter (fun j => i+A*(gap i x+1)≤j)=∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr;intro j m
        obtain ⟨u,y⟩ := Finset.mem_filter.mp m
        have := Finset.mem_range.mp u;rw [pow_zero] at this;omega
      unfold score tail;rw [r];simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      exact (price _ _ _ _).trans (add_le_add ih ((div_le_iff₀' (by positivity)).mpr (f m)))
  apply e.not_ge
  apply le_trans _ ((z J).trans (s.sum_le_tsum _ (fun k _ => v k)))
  have l : J≤ i+4^J := (Nat.lt_two_pow_self (n:=J)).le.trans
    ((Nat.pow_le_pow_left (by decide) _).trans (Nat.le_add_left _ _))
  unfold score tail
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ (Finset.range_mono l))
    (fun _ _ _ => by unfold share;positivity)

theorem forced (bad : ∃ x, 0<x ∧ ¬Converges x) {A : ℕ} (a : 0<A) (w : ℕ)
    {b : ℕ → ℝ} (s : Summable b) (v : ∀ k, 0≤b k) :
    ∀ᶠ k in atTop, ∃ h, edge k≤h ∧ h<edge (k+1) ∧
      ∀ L : ℕ, 64≤L → L≤1024 →
      ∃ B F S I J, Grid h L B F S I J ∧ (∀ x∈S, RichBlock A w h x b) ∧
        ¬ForestProfile.Menu L B F S I J := by
  filter_upwards [GuardRatioGrid.forced bad A w (tsum_nonneg v)] with k g
  obtain ⟨h,p,q,t⟩ := g
  refine ⟨h,p,q,fun L l r => ?_⟩
  obtain ⟨B,F,S,I,J,d,u,e⟩ := t L l r
  refine ⟨B,F,S,I,J,d,?_,e⟩
  intro x m z y
  obtain ⟨N,j⟩ := u x m z y
  exact find a s v j
#print axioms price
#print axioms forced
end
end GuardRatioBlock
