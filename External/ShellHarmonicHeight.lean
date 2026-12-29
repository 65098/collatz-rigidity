import ShellEntryHeight
import FloorRepeat
import UnitEntryBudget

/-! A terminal list with high escaping classes costs at most one
first-entrance budget per distinct terminal, at any common clock. -/
namespace ShellHarmonicHeight
open Finset Filter Topology CrossScale Q1Retention PeriodPropagation ShellInput RecordShare
variable {L n b y : ℕ} {B : Finset ℕ}

theorem injective (p : 0<b) (e : S^[n] b=y) (g : Function.Injective (run y)) :
    Function.Injective (run b) := by
  obtain ⟨j,_,v⟩ := reach b p n
  apply (FloorRepeat.injShift b j).mpr
  rwa [v,e]

theorem zero (o : y%2=1) (a : 2^L ≤ FloorCanonical.least y) : 0 ∉ bad y L := by
  intro m
  obtain ⟨b,q,p,j,w⟩ := ShellEntryHeight.source m
  exact q.not_ge (a.trans ((FloorCanonical.spec (by omega : 0<y)).2.2 b
    (by omega) (ShellEntryHeight.meet o p w)))

theorem single (l : 64≤L) (o : y%2=1) (g : Function.Injective (run y))
    (a : 2^L ≤ FloorCanonical.least y) (q : ∀ b ∈ B, b%2=1 ∧ S^[n] b=y) :
    saved*(∑ b ∈ B, (1:ℝ)/b) ≤ cost L := by
  have p : 0<y := by omega
  have t := ShellInput.tail (B:=B) (i:=fun _ => 0) (j:=fun _ => n) l p g
    (fun b hb => ⟨(q b hb).1,ShellRow.first (i:=0) (j:=n) p g (q b hb).2 (fun _ _ h => by omega)⟩)
    (fun _ _ => zero o a)
  apply le_trans _ t
  rw [mul_sum]
  apply sum_le_sum
  intro b hb
  obtain ⟨ob,e⟩ := q b hb
  rw [mul_one_div]
  exact div_le_div_of_nonneg_right
    (UnitEntryBudget.bounds ob (injective (by omega) e g) n).1 (by positivity)

theorem total (l : 64≤L) (q : ∀ b ∈ B, b%2=1)
    (a : ∀ y ∈ B.image (S^[n]), Function.Injective (run y) ∧ 2^L ≤ FloorCanonical.least y) :
    saved*(∑ b ∈ B, (1:ℝ)/b) ≤ (B.image (S^[n])).card * cost L := by
  rw [←sum_fiberwise_of_maps_to (g:=S^[n]) (t:=B.image (S^[n])) (fun b hb =>
    mem_image_of_mem _ hb),mul_sum,←nsmul_eq_mul,←sum_const]
  apply sum_le_sum
  intro y hy
  have o : y%2=1 := by
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    have := q b hb
    exact PeriodSpine.oddIter (by omega) this n
  exact single (n:=n) l o (a y hy).1 (a y hy).2 fun b hb =>
    ⟨q b (mem_filter.mp hb).1,(mem_filter.mp hb).2⟩

theorem singlePath (l : 64≤L) (o : y%2=1) (g : Function.Injective (run y))
    (q : ∀ b ∈ B, b%2=1 ∧ S^[n] b=y ∧ ∀ i≤n, 2^L ≤ S^[i] b) :
    saved*(∑ b ∈ B, (1:ℝ)/b) ≤ cost L := by
  have p : 0<y := by omega
  have w (b) (hb : b ∈ B) : b%2=1 ∧ enters y b 0 n :=
    ⟨(q b hb).1,ShellRow.first (i:=0) (j:=n) p g (q b hb).2.1 (fun _ _ h => by omega)⟩
  apply le_trans (b:=∑ b ∈ B, weight b n / (b:ℝ))
  · rw [mul_sum]
    apply sum_le_sum
    intro b hb
    obtain ⟨ob,e,_⟩ := q b hb
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right
      (UnitEntryBudget.bounds ob (injective (by omega) e g) n).1 (by positivity)
  apply (NearShare.share (i:=fun _ => 0) (j:=fun _ => n) (by omega : 0<L) g w).trans
  have c := NearMix.base_pos.trans_le NearMix.le_C
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply ShellTotal.large l p g
  · intro z hz
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hz
    exact NearShare.candidate L (w b hb).1 (w b hb).2
  intro z hz
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hz
  exact (q b hb).2.2 (NearShare.t L b n) (Classical.choose_spec (NearSplit.split L b n)).1

theorem totalPath (l : 64≤L) (q : ∀ b ∈ B, b%2=1 ∧ ∀ i≤n, 2^L ≤ S^[i] b)
    (a : ∀ y ∈ B.image (S^[n]), Function.Injective (run y)) :
    saved*(∑ b ∈ B, (1:ℝ)/b) ≤ (B.image (S^[n])).card * cost L := by
  rw [←sum_fiberwise_of_maps_to (g:=S^[n]) (t:=B.image (S^[n])) (fun b hb =>
    mem_image_of_mem _ hb),mul_sum,←nsmul_eq_mul,←sum_const]
  apply sum_le_sum
  intro y hy
  have o : y%2=1 := by
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    have := (q b hb).1
    exact PeriodSpine.oddIter (by omega) this n
  apply singlePath (n:=n) l o (a y hy)
  intro b hb
  obtain ⟨m,e⟩ := mem_filter.mp hb
  exact ⟨(q b m).1,e,(q b m).2⟩

theorem decay : Tendsto cost atTop (𝓝 0) := by
  have v := ShellSharp.rate_pos
  have d := ShellSum.nonneg
  have p := NearMix.base_pos.trans_le NearMix.le_C
  have q := (tendsto_pow_const_mul_const_pow_of_lt_one 6
    (by positivity : (0:ℝ)≤ShellSharp.rate/2) (by norm_num [ShellSharp.rate])).const_mul
      (4*NearMix.C*55*8*ShellSum.D)
  rw [mul_zero] at q
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds q
  · filter_upwards with L
    unfold cost
    positivity
  filter_upwards [eventually_ge_atTop 1] with L t
  have u : (1:ℝ)≤L := by exact_mod_cast t
  unfold cost
  apply le_trans (b:=4*NearMix.C*(L:ℝ)^3 *
    (55*(2*(L:ℝ))^3*(ShellSharp.rate/2)^L*ShellSum.D))
  · gcongr;linarith
  exact le_of_eq (by ring)

theorem uniformPath {ε : ℝ} (e : 0<ε) :
    ∀ᶠ L in atTop, ∀ n : ℕ, ∀ B : Finset ℕ,
      (∀ b ∈ B, b%2=1 ∧ ∀ i≤n, 2^L ≤ S^[i] b) →
      (∀ y ∈ B.image (S^[n]), Function.Injective (run y)) →
      (∑ b ∈ B, (1:ℝ)/b) ≤ ε*(B.image (S^[n])).card := by
  have p := saved_pos
  filter_upwards [eventually_ge_atTop 64,decay.eventually (gt_mem_nhds (mul_pos p e))]
    with L l u
  intro n B q a
  apply le_of_mul_le_mul_left _ p
  apply (totalPath l q a).trans
  rw [←mul_assoc,mul_comm (saved*ε)]
  exact mul_le_mul_of_nonneg_left u.le (by positivity)

#print axioms single
#print axioms total
#print axioms singlePath
#print axioms totalPath
#print axioms decay
#print axioms uniformPath
end ShellHarmonicHeight
