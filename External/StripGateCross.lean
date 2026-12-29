-- Lean 4.30.0-rc2. Previous hits of the *same* source in a sixth-power block.
import StripGateOverlap
namespace StripGateCross
open StripGateClock StripGatePixel StripGateDual StripGateOverlap StripGateWide
open ForestGateFamily ForestGateUniversal GuardSourceTower ForestLiveRate
open GateTest StripReturn Finset Classical
noncomputable section

def cubic (n : ℕ) := (n+1)^3
def early (n h : ℕ) := (Ico ((n+1)^6+1) h).filter fun k => n/2<h-k
def hard (h : ℕ) := (both h).filter fun y => many both cubic id h y

theorem paid : Summable (mass (few both cubic id)) := by
  obtain ⟨s,l,k⟩ := StripReturnLane.cubic
  exact ForestGateHistory.paid (fun _ _ m => edgeOf (mem_filter.mp m).1) s l k

theorem criterion : (∀ x, 0<x → Converges x) ↔ Summable (mass hard) := by
  constructor
  · intro f
    have e : hard = fun _ => ∅ := by
      funext h
      apply eq_empty_iff_forall_notMem.mpr
      intro y s
      have v := (mem_filter.mp (edgeOf (mem_filter.mp (mem_filter.mp s).1).1)).2.2
      exact v.2 (f _ (Nat.succ_pos _))
    rw [e]
    exact summable_zero.congr (fun _ => by simp [mass])
  intro g
  apply StripGateDual.criterion.mpr
  apply Summable.of_nonneg_of_le (fun _ => by unfold scaled;positivity) _ ((g.add paid).mul_left 8)
  intro h
  have s : both h⊆hard h ∪ few both cubic id h := by
    intro y r
    by_cases u : many both cubic id h y
    · exact mem_union_left _ (mem_filter.mpr ⟨r,u⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨r,u⟩)
  have z := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card s).trans (card_union_le _ _))
  rw [Nat.cast_add] at z
  apply (StripGateClock.cost both h).trans
  unfold mass
  rw [pow_succ,← add_div]
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left z (by norm_num : (0:ℝ)≤4))
    (by positivity : (0:ℝ)≤2^h)).trans_eq (by ring)

theorem bandEq (n : ℕ) : edge cubic n=(n+1)^6+1 := by unfold edge cubic; rw [← pow_mul]

theorem earlier {h n y} (r : InBlock h n) (s : y∈hard h) :
    n/2+1 ≤ ((early n h).filter fun k => prefixAt y k∈both k).card := by
  obtain ⟨m,a,b,e⟩ := (mem_filter.mp s).2
  rw [bandEq] at a b
  have z : m=n := ForestGateUniversal.unique ⟨a,Nat.le_of_lt_succ b⟩ r
  subst m
  let J := (early n h).filter fun k => prefixAt y k∈both k
  have x : visits (band both cubic n) h y ⊆ J ∪ Ico (h-n/2) h := by
    intro k p
    obtain ⟨l,u⟩ := mem_filter.mp p
    have t := mem_range.mp l
    by_cases g : n/2<h-k
    · unfold band at u
      split at u
      next b =>
        rw [bandEq] at b
        exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ico.mpr ⟨b.1,t⟩,g⟩,u⟩)
      simp at u
    exact mem_union_right _ (mem_Ico.mpr ⟨by omega,t⟩)
  have q := e.trans_le ((card_le_card x).trans (card_union_le _ _))
  rw [Nat.card_Ico] at q
  change n<J.card+(h-(h-n/2)) at q
  change n/2+1≤J.card
  omega

theorem parameters {h n k} (a : 5000≤n) (r : InBlock h n) (p : k∈early n h) :
    InBlock k n ∧ k<h ∧ h-k≤bits n ∧ valid h (height n) (bits n) ∧ valid k (height n) (bits n) := by
  obtain ⟨f,t⟩ := mem_Ico.mp (mem_filter.mp p).1
  have e : InBlock k n := ⟨f,t.le.trans r.2⟩
  refine ⟨e,t,?_,(params (by omega) r).1,(params (by omega) e).1⟩
  have l := Nat.pow_le_pow_left (show 100*(n+2)≤101*(n+1) by omega) 6
  rw [mul_pow,mul_pow] at l
  unfold bits
  have := r.2
  omega

abbrev Lists := ℕ → ℕ → Finset (ℕ × ℕ)
def covers (A : Lists) (n : ℕ) :=
  ∀ h, InBlock h n → ∀ k∈early n h, ∀ y∈hard h, prefixAt y k∈both k →
    ∃ u∈A h k, link h k (height n) (bits n) y u

theorem charge {A : Lists} {n h : ℕ} (a : 5000≤n) (r : InBlock h n) (p : covers A n) :
    (hard h).card*(n/2+1) ≤ ∑ k∈early n h, 6*(A h k).card*(livePool (k-bits n)).card := by
  let S := fun k => scope h k (height n) (bits n) (A h k)
  have q (y) (t : y∈hard h) : n/2+1≤∑ k∈early n h, if y∈S k then 1 else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    apply (earlier r t).trans
    apply card_le_card
    intro k b
    obtain ⟨l,g⟩ := mem_filter.mp b
    exact mem_filter.mpr ⟨l,mem_filter.mpr ⟨(mem_filter.mp t).1,g,p h r k l y t g⟩⟩
  rw [← smul_eq_mul,← sum_const]
  apply (sum_le_sum q).trans
  rw [sum_comm]
  apply sum_le_sum
  intro k l
  obtain ⟨_,t,x,b,z⟩ := parameters a r l
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact (card_le_card (show ((hard h).filter fun y => y∈S k) ⊆ S k from
    fun _ c => (mem_filter.mp c).2)).trans (StripGateOverlap.count t x b z (A h k))

#print axioms criterion
#print axioms earlier
#print axioms parameters
#print axioms charge
end
end StripGateCross
