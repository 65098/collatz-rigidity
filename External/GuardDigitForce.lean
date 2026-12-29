-- Lean 4.30.0-rc2. All pairs in one cube, at arbitrary common gates in a linear range.
import GuardDigitGate
namespace GuardDigitForce
open GuardDigitGate GuardMassReduce GuardMassCube GuardMassDigit GuardMissEnergy
open GuardSourceTower GuardBloomCost IslandPortDigitLong StripGateClock IslandPortLowShare
open IslandLadderMass GuardRunStack ForestSmallFraction Finset Classical Filter
noncomputable section
variable (P : Family)
def clean (j : ℕ) := (P j) ∩ Good j
theorem retain (s : ∀ j,P j⊆DepthPool.pool j) (p : ¬Small P) : ¬Small (clean P) := by
  let E := fun j => (range (2*2^j)).filter (exceptional j)
  have z : Summable (mass E) := by
    apply Summable.of_nonneg_of_le (fun _ => by unfold mass;positivity) _ IslandLadderMass.paid
    intro j
    unfold mass rate E
    rw [StripLaw.count]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  have r : Small E := by
    intro ε e
    have v : ∀ j, 0≤mass E j := fun _ => by unfold mass;positivity
    exact ⟨_,tsum_nonneg v,fun q T _ => (z.sum_le_tsum T (fun i _ => v i)).trans
      (le_add_of_nonneg_right (by positivity : 0≤ε*q))⟩
  intro h
  apply IslandPortDigitLong.retain P s p
  apply GuardMassReduce.mono _ (join h r)
  intro j y m
  obtain ⟨v,l⟩ := mem_filter.mp m
  have u : y∈range (2*2^j) := by rw [← pow_succ'];exact fitsPool _ (s j v)
  by_cases t : exceptional j y
  · exact mem_union_right _ (mem_filter.mpr ⟨u,t⟩)
  exact mem_union_left _ (mem_inter.mpr ⟨v,mem_filter.mpr ⟨mem_filter.mpr
    ⟨mem_filter.mpr ⟨u,source (s j v)⟩,l⟩,t⟩⟩)

def group (T : Finset ℕ) (b : ℕ) := word (pattern (clean P) T) (T.sup id) b
def cut (j a y : ℕ) := y%2^(j-a+1)
def projected (T : Finset ℕ) (b a h : ℕ) := (group P T b (h+a)).image (cut (h+a) a)
theorem top {T : Finset ℕ} {b j a y : ℕ} (m : y∈group P T b j) (v : a∈T) :
    y/2^(j-a+1)=b/2^(T.sup id-a) := by
  obtain ⟨p,e⟩ := mem_filter.mp m
  have r : a≤T.sup id := le_sup (f:=id) v
  have l : T.sup id≤j := Finset.sup_le fun i z => ((mem_filter.mp p).2 i z).1
  rw [← e,Nat.div_div_eq_div_mul,← pow_add,show j-T.sup id+1+(T.sup id-a)=j-a+1 by omega]

theorem projection {T : Finset ℕ} {b j a : ℕ} (v : a∈T) (l : a≤j) :
    (projected P T b a (j-a)).card=(group P T b j).card := by
  rw [projected,Nat.sub_add_cancel l]
  apply card_image_iff.mpr
  intro y m z n e
  have h := Nat.mod_add_div y (2^(j-a+1))
  unfold cut at e
  rw [e,top P m v,← top P n v,Nat.mod_add_div] at h
  exact h.symm

theorem pairAt {T : Finset ℕ} {b j a c x : ℕ} (v : a∈T) (w : c∈T) (l : a<c) (h : c≤j)
    (m : x∈projected P T b a (j-a)) :
    x∈word (pair (clean P) (c-a)) (c-a) (b/2^(T.sup id-c)%2^(c-a)) (j-a) := by
  rw [projected,Nat.sub_add_cancel (by omega : a≤j)] at m
  obtain ⟨y,u,rfl⟩ := mem_image.mp m
  have z := (mem_filter.mp (mem_filter.mp u).1).2
  unfold cut
  rw [word,mem_filter,show j-a-(c-a)=j-c by omega]
  constructor
  · refine mem_filter.mpr ⟨(z a v).2,by omega,?_⟩
    rw [show j-a-(c-a)=j-c by omega,Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega : j-c+1≤j-a+1))]
    exact (z c w).2
  rw [show j-a+1=j-c+1+(c-a) by omega,pow_add,Nat.mod_mul,← top P u w,
      Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),Nat.div_eq_of_lt (Nat.mod_lt _ (Nat.two_pow_pos _)),zero_add]
theorem lift (C : ℝ) (_p : 0<C) (g : ∀ j t : ℕ, t≤j/2 →
    (2:ℝ)^t*(ForestLiveRate.livePool (j-t)).card ≤ C*(ForestLiveRate.livePool j).card)
    {T : Finset ℕ} {a j b : ℕ} (v : a∈T) (h : a≤j/2) :
    2^a * fraction (group P T b) j ≤ C*fraction (projected P T b a) (j-a) := by
  have q (i) : 0<((ForestLiveRate.livePool i).card:ℝ) := by
    have f := ForestLiveFloor.bound i
    unfold mass at f
    by_contra! n
    have e := le_antisymm n (Nat.cast_nonneg _)
    rw [e] at f
    norm_num at f
  unfold fraction
  rw [projection P v (by omega),← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ (q _) (q _)]
  exact le_trans (le_of_eq (by ring)) ((mul_le_mul_of_nonneg_left (g j a h)
    (Nat.cast_nonneg (α:=ℝ) (group P T b j).card)).trans_eq (by ring))

def spread (T : Finset ℕ) (b j : ℕ) (δ : ℝ) :=
  ∀ a∈T, ∀ c∈T, a<c → ∀ r : ℕ, j/20≤r → r≤(j-T.sup id)/10 →
    ∀ Z : Finset ℝ, (∀ y∈projected P T b a (j-a), seen (c-a) (j-a) (2^r) y Z) →
        δ*2^(c+(j-a)/4096) ≤ Z.card*(12*(j:ℝ)+2)

theorem joint (s : ∀ j,P j⊆DepthPool.pool j) :
    ∃ B : ℝ, 0<B ∧ ∀ T b, ∀ᶠ j in atTop, spread P T b j (fraction (group P T b) j/B) := by
  obtain ⟨C,p,g⟩ := GuardDigitIndex.compare
  obtain ⟨D,e,h⟩ := GuardDigitGate.relative
  obtain ⟨N,n⟩ := eventually_atTop.mp StripGateClock.large
  refine ⟨C*D,by positivity,fun T b => ?_⟩
  filter_upwards [eventually_ge_atTop (N+5*T.sup id)] with j l
  intro a v c w t r u f Z z
  have ac : a≤T.sup id := le_sup (f:=id) v
  have cc : c≤T.sup id := le_sup (f:=id) w
  have y : j-a-(c-a)=j-c := by omega
  have m := h (P:=clean P) (U:=projected P T b a)
    (fun i => inter_subset_left.trans (s i)) (fun _ => inter_subset_right)
    (d:=c-a) (j:=j-a) (by omega) (by omega) (n _ (by omega))
    (n _ (by omega)) (r:=r) (by omega) (by omega) (Z:=Z)
    (b:=b/2^(T.sup id-c)%2^(c-a)) (fun _ v0 => ⟨pairAt P v w t (by omega) v0,z _ v0⟩)
  have k := lift P C p g (b:=b) v (j:=j) (by omega)
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),
    show c+(j-a)/4096=a+(c-a+(j-a)/4096) by omega,pow_add]
  have d : 12*((j-a:ℕ):ℝ)+2≤12*(j:ℝ)+2 := by gcongr;exact Nat.sub_le _ _
  apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left d
    (Nat.cast_nonneg (α:=ℝ) Z.card)) (by positivity : 0≤C*D))
  linarith only [mul_le_mul_of_nonneg_left k (by positivity : 0≤(2:ℝ)^(c-a+(j-a)/4096)),
    mul_le_mul_of_nonneg_left m p.le]
theorem forced (s : ∀ j,P j⊆DepthPool.pool j) (p : ¬Small P) (W n : ℕ) :
    ∃ T, Cube W n T ∧ T.card=2^n ∧ ∃ b<2^(T.sup id), ∃ δ B : ℝ, 0<δ ∧ 0<B ∧
      (∀ᶠ j in atTop, δ < fraction (group P T b) j → spread P T b j (δ/B)) ∧
      ∃ᶠ q : ℕ in atTop, δ*q^2 <
        (((range (q^2)).filter fun j => δ < fraction (group P T b) j).card:ℝ) := by
  obtain ⟨T,h,t,b,o,δ,e,f⟩ := ForestCubeDensity.forced (clean P)
    (fun i => inter_subset_left.trans (s i)) (retain P s p) W n
  obtain ⟨B,c,g⟩ := joint P s
  refine ⟨T,h,t,b,o,δ,B,e,c,?_,f⟩
  filter_upwards [g T b] with j a
  intro q i m k u d r l v Z z
  exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right q.le c.le)
    (by positivity)).trans (a i m k u d r l v Z z)
#print axioms retain
#print axioms pairAt
#print axioms joint
#print axioms forced
end
end GuardDigitForce
