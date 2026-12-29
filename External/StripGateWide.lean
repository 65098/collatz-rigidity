-- Lean 4.30.0-rc2. Use the merged ForestGatePacking and avoid TWO lists
-- simultaneously on the *same* long prefix chain.
import StripGateRepeat
import ForestGatePacking
namespace StripGateWide
open StripGateClock StripGatePixel StripGateShare ForestGateFamily ForestGateUniversal
open GateTest FloorVisits CrossScale ForestGateKept Filter Finset Classical
noncomputable section
def cap (n : ℕ) := 2^((n+1)^6/20)
def bits (n : ℕ) := (n+1)^6/13

theorem params {j n : ℕ} (a : 20≤n) (u : InBlock j n) :
    valid j (height n) (bits n) ∧ j/40≤bits n ∧ (j+1)^2*cap n≤2^(bits n) := by
  obtain ⟨h,e,b,f,y⟩ := ForestGatePaths.size a u.1 u.2
  have c := IslandPortDigitAfter.wide h
  have t : gap j ≤ IslandPortDigitAfter.clock j :=
    (Nat.log2_lt (by omega : 6*j≠0)).mpr ((show 6*j≤7*j by omega).trans_lt Nat.lt_log2_self)
  have r : j+1 ≤ 2^IslandPortDigitAfter.clock j :=
    (show j+1≤7*j by omega).trans Nat.lt_log2_self.le
  refine ⟨⟨h,e,b,f,?_⟩,?_,?_⟩
  · unfold height span bits;omega
  · unfold bits;omega
  apply (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left r 2)).trans
  unfold cap
  rw [← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by unfold bits;omega)

def during (N j n : ℕ) := N≤n ∧ InBlock j n
def phaseSet (N : ℕ) (F : ℕ → Finset ℕ) (j : ℕ) :=
  if a : ∃ n, during N j n then part j (height a.choose) (bits a.choose) (F a.choose) else ∅

theorem paid {N : ℕ} (a : 20≤N) {F : ℕ → Finset ℕ} (p : ∀ n, N≤n → (F n).card≤cap n) :
    Summable (scaled (phaseSet N F)) := by
  obtain ⟨C,c,g⟩ := StripGateShare.bound
  have z : Summable (fun h : ℕ => 1/((h:ℝ)+1)^2) := by
    simpa using (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by decide : 1<2))
  apply Summable.of_nonneg_of_le (fun _ => by unfold scaled;positivity) _ (z.mul_left C)
  intro j
  unfold scaled phaseSet
  split
  next b =>
    obtain ⟨l,u⟩ := b.choose_spec
    obtain ⟨v,_,t⟩ := params (a.trans l) u
    apply le_trans (div_le_self (by positivity) (by simp : (1:ℝ)≤1+j.sqrt))
    apply (g v (F b.choose)).trans
    apply mul_le_mul_of_nonneg_left _ c
    rw [bill,div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm]
    exact_mod_cast (Nat.mul_le_mul_left _ (p _ l)).trans t
  simp only [card_empty,Nat.cast_zero,zero_div]
  positivity

def U (D : Book) (N : ℕ) (F : ℕ → Finset ℕ) (j : ℕ) :=
  P D j \ (StripGateRepeat.bad j ∪ phaseSet N F j)

theorem survives {D : Book} (s : ForestGateTrim.Small D) {N : ℕ} (a : 20≤N)
    {F : ℕ → Finset ℕ} (p : ∀ n, N≤n → (F n).card≤cap n)
    (v : ∃ x, 0<x ∧ ¬Converges x) : ¬Summable (scaled (U D N F)) := by
  rintro f
  obtain ⟨x,l,h⟩ := v
  apply h
  apply (ForestGateKept.criterion s).mpr _ x l
  have t : Summable (scaled StripGateRepeat.bad) := by
    apply Summable.of_nonneg_of_le (fun _ => by unfold scaled;positivity) _
      (StripGateRepeat.paid.mul_left 8)
    intro i
    exact (cost _ i).trans_eq (by unfold GuardSourceTower.mass;rw [pow_succ];field_simp;ring)
  apply Summable.of_nonneg_of_le (fun _ => by unfold scaled;positivity) _ (f.add (t.add (paid a p)))
  intro j
  have b : P D j ⊆ U D N F j ∪ (StripGateRepeat.bad j ∪ phaseSet N F j) := by
    intro y m
    by_cases e : y∈StripGateRepeat.bad j ∪ phaseSet N F j
    · exact mem_union_right _ e
    exact mem_union_left _ (mem_sdiff.mpr ⟨m,e⟩)
  simp only [scaled,← add_div,← Nat.cast_add]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact Nat.cast_le.mpr ((card_le_card b).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_union_le _ _) _)))

def Free (n : ℕ) (Z F : Finset ℕ) :=
  ∃ (y : ℕ) (I : Finset ℕ), n<I.card ∧ ∀ j∈I, InBlock j n ∧
    prefixAt y j ∈ IslandPortDigitGate.pool j ∧ prefixAt y j ∉ StripGateRepeat.bad j ∧
    ∀ m z, Landing (2^height n) (prefixAt y j) z m →
      z∉Z ∧ phase j (bits n) z m (Clock24.odds (prefixAt y j) m) ∉ F

theorem forced (v : ∃ x, 0<x ∧ ¬Converges x) :
    ∃ᶠ n in atTop, ∀ Z F : Finset ℕ, Z.card≤cap n → F.card≤cap n → Free n Z F := by
  by_contra fail
  obtain ⟨N,r⟩ := eventually_atTop.mp (((not_frequently.mp fail).and
    ForestGateCapacity.bound).and (eventually_ge_atTop 20))
  have ex (n : ℕ) : ∃ Z F : Finset ℕ, N≤n →
      Z.card ≤ cap n ∧ F.card≤cap n ∧ ¬Free n Z F := by
    by_cases l : N≤n
    · have f := (r n l).1.1
      push Not at f
      obtain ⟨Z,F,p,q,e⟩ := f
      exact ⟨Z,F,fun _ => ⟨p,q,e⟩⟩
    exact ⟨∅,∅,fun t => (l t).elim⟩
  choose Z F hz using ex
  let A (j b n : ℕ) := during N j n ∧ b=height n
  let D : Book := fun j b => if h : ∃ n, A j b n then Z h.choose else ∅
  have small : ForestGateTrim.Small D := by
    apply Eventually.of_forall
    intro j b _ _
    unfold D
    split
    next h =>
      obtain ⟨⟨l,t⟩,e⟩ := h.choose_spec
      conv_rhs => rw [e]
      exact (Nat.mul_le_mul_left _ (hz _ l).1).trans ((r _ l).1.2 j t.1 t.2)
    simp
  have h0 := survives small (r N le_rfl).2 (F:=F) (fun n l => (hz n l).2.1) v
  have s : ∀ j, U D N F j ⊆ IslandPortLowShare.edge j :=
    fun j => sdiff_subset.trans (edgeSub D j)
  obtain ⟨n,⟨y,T,c,p⟩,l⟩ :=
    ((ForestGateHistory.often s h0).and_eventually (eventually_ge_atTop N)).exists
  apply (hz n l).2.2
  refine ⟨y,T,c,?_⟩
  intro j a
  obtain ⟨b,e,o⟩ := p j a
  obtain ⟨m,d⟩ := mem_sdiff.mp o
  have g : InBlock j n := ⟨b,e⟩
  have t := (params (r _ l).2 g).1
  have h := ForestGateKept.sub D j m
  refine ⟨g,h,fun z => d (mem_union_left _ z),fun i z q => ?_⟩
  constructor
  · have f := ForestGateKept.avoid m t.2.2.1 t.2.2.2.1 q
    have w : ∃ k, A j (height n) k := ⟨n,⟨l,g⟩,rfl⟩
    unfold D at f
    rwa [dif_pos w,ForestGateUniversal.unique w.choose_spec.1.2 g] at f
  intro u
  apply d
  apply mem_union_right
  have w : ∃ k, during N j k := ⟨n,l,g⟩
  rw [phaseSet,dif_pos w,ForestGateUniversal.unique w.choose_spec.2 g]
  exact mem_filter.mpr ⟨(mem_sdiff.mp h).1,z,i,q,u⟩

#print axioms params
#print axioms paid
#print axioms survives
#print axioms forced
end
end StripGateWide
