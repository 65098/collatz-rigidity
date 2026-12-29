-- Lean 4.30.0-rc2. Simultaneous avoidance of cross-arm pair lists,
-- including lists chosen as a function of the entire true boundary set.
import StripGateBridge
namespace StripGateAvoid
open StripGateClock StripGateDual StripGateBridge ForestGateFamily ForestGateUniversal
open ForestLiveRate GuardSourceTower GateTest Finset Classical
noncomputable section

abbrev Book := ℕ → ℕ → ℕ → Finset (ℕ × ℕ)
def fee (h : ℕ) := 6*(6*h+1)^4*(h+1)^3
def admissible (Z : Book) :=
  ∀ n, 5000≤n → ∀ h, InBlock h n → ∀ k, InBlock k n → k<h →
    (Z n h k).card*fee h ≤ 2^(precision n+(h-k))
def rows (Z : Book) (n h : ℕ) :=
  ((range h).filter fun k => InBlock k n).biUnion fun k => caught n h k (Z n h k)
def loss (Z : Book) (h : ℕ) :=
  if p : ∃ n, 5000≤n ∧ InBlock h n then rows Z p.choose h else ∅

theorem single {Z : Book} (v : admissible Z) {n h k} (a : 5000≤n) (p : InBlock h n)
    (q : InBlock k n) (l : k<h) :
    (caught n h k (Z n h k)).card*(h+1)^3 ≤ 2^(h+1) := by
  have t := (tune a q).1
  have e : precision n≤k := by unfold StripGatePixel.valid span at t;omega
  have b : (livePool (k-precision n)).card≤2^(k-precision n+1) :=
    (card_filter_le _ _).trans (card_range _).le
  apply le_trans (Nat.mul_le_mul_right _ (StripGateBridge.count a p q l _))
  rw [show 6*((Z n h k).card*(6*h+1)^4)*(livePool (k-precision n)).card*(h+1)^3 =
    (Z n h k).card*fee h*(livePool (k-precision n)).card by unfold fee;ring]
  apply le_trans (Nat.mul_le_mul (v n a h p k q l) b)
  rw [← pow_add,show precision n+(h-k)+(k-precision n+1)=h+1 by omega]

theorem size {Z : Book} (v : admissible Z) (h) :
    (loss Z h).card*(h+1)^2≤2^(h+1) := by
  unfold loss
  split
  next m =>
    obtain ⟨a,p⟩ := m.choose_spec
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos h)
    rw [mul_assoc,← pow_succ]
    unfold rows
    apply le_trans (Nat.mul_le_mul_right _ card_biUnion_le)
    rw [sum_mul,mul_comm (2^(h+1)) (h+1)]
    apply (sum_le_card_nsmul _ _ (2^(h+1)) (fun k e => single v a p
      (mem_filter.mp e).2 (mem_range.mp (mem_filter.mp e).1))).trans
    rw [smul_eq_mul]
    exact Nat.mul_le_mul_right _ ((card_filter_le _ _).trans
      ((card_range _).le.trans (Nat.le_succ h)))
  simp

theorem paid {Z : Book} (v : admissible Z) : Summable (scaled (loss Z)) := by
  have g : Summable (fun h : ℕ => 1/((h:ℝ)+1)^2) := by
    simpa using (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by decide : 1<2))
  apply Summable.of_nonneg_of_le (fun _ => by unfold scaled;positivity) _ (g.mul_left 8)
  intro h
  apply (StripGateClock.cost _ _).trans
  have c : ((loss Z h).card:ℝ)*((h:ℝ)+1)^2 ≤ 2^(h+1) := by exact_mod_cast size v h
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  rw [pow_succ (2:ℝ) h] at c
  linarith only [c]

def keep (Z : Book) (h : ℕ) := both h \ loss Z h
theorem criterion {Z : Book} (v : admissible Z) :
    (∀ x, 0<x → Converges x) ↔ Summable (scaled (keep Z)) := by
  rw [StripGateDual.criterion]
  constructor
  · intro a
    apply Summable.of_nonneg_of_le (fun _ => by unfold scaled;positivity) _ a
    intro h
    exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (card_le_card sdiff_subset)) (by positivity)) (by positivity)
  intro a
  apply Summable.of_nonneg_of_le (fun _ => by unfold scaled;positivity) _ (a.add (paid v))
  intro h
  have s : both h⊆keep Z h ∪ loss Z h := by
    intro y t
    by_cases l : y∈loss Z h
    · exact mem_union_right _ l
    exact mem_union_left _ (mem_sdiff.mpr ⟨t,l⟩)
  unfold scaled
  rw [← add_div,← add_div,← Nat.cast_add]
  exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (Nat.cast_le.mpr
    ((card_le_card s).trans (card_union_le _ _))) (by positivity)) (by positivity)

def family (Z : Book) (n : ℕ) :=
  ∃ (y : ℕ) (I : Finset ℕ), n<I.card ∧
    (∀ h∈I, InBlock h n ∧ prefixAt y h∈both h) ∧
    ∀ h∈I, ∀ k∈I, k<h → ∃ z v, bridge n h k (prefixAt y h) z v ∧ (z,v)∉Z n h k

theorem forced {Z : Book} (v : admissible Z) (bad : ∃ x, 0<x ∧ ¬Converges x) :
    ∃ᶠ n in Filter.atTop, family Z n := by
  have f : ¬Summable (scaled (keep Z)) := by
    intro g
    obtain ⟨x,p,t⟩ := bad
    exact t ((criterion v).mpr g x p)
  have w := ForestGateHistory.often (S:=keep Z) (fun _ _ t =>
    edgeOf (mem_filter.mp (mem_sdiff.mp t).1).1) f
  apply (w.and_eventually (Filter.eventually_ge_atTop 5000)).mono
  rintro n ⟨⟨y,I,c,b⟩,a⟩
  have g (h) (e : h∈I) : InBlock h n ∧ prefixAt y h∈both h :=
    ⟨⟨(b h e).1,(b h e).2.1⟩,(mem_sdiff.mp (b h e).2.2).1⟩
  refine ⟨y,I,c,g,?_⟩
  intro h r k t l
  obtain ⟨p,u⟩ := g h r
  obtain ⟨q,d⟩ := g k t
  have m : prefixAt (prefixAt y h) k=prefixAt y k :=
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega : k+1≤h+1))
  obtain ⟨z,v,e⟩ := realise a p q u (by rw [m];exact d)
  refine ⟨z,v,e,fun l0 => (mem_sdiff.mp (b h r).2.2).2 ?_⟩
  have j : ∃ i, 5000 ≤ i ∧ InBlock h i := ⟨n,a,p⟩
  rw [loss,dif_pos j,ForestGateUniversal.unique j.choose_spec.2 p]
  exact mem_biUnion.mpr ⟨k,mem_filter.mpr ⟨mem_range.mpr l,q⟩,
    mem_filter.mpr ⟨u,z,v,l0,e⟩⟩

#print axioms single
#print axioms size
#print axioms paid
#print axioms criterion
#print axioms forced
end
end StripGateAvoid
