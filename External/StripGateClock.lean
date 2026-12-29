-- Lean 4.30.0-rc2. A common gate on every square block. Requires IslandPortLowShare.
import IslandPortLowShare
import StripLandingCell
import ForestTurnBlocks
namespace StripGateClock
open IslandLadder IslandLadderMass IslandRestart CrossScale Clock24 FloorVisits Filter
open IslandPortLowShare ForestLiveRate GuardRunStack GateTest GuardSourceTower Finset Classical
noncomputable section

def Good (j : ℕ) := (kept j).filter fun x => ¬exceptional j x
def scaled (S : ℕ → Finset ℕ) (j : ℕ) :=
  ((S j).card:ℝ)/(livePool j).card / (1+(j.sqrt:ℝ))
def gate (q : ℕ) := q^2/10
def gap (h : ℕ) := (6*h).log2+1
def span (h b : ℕ) := b-gap h

theorem large : ∀ᶠ h : ℕ in atTop, 1000000≤h ∧ gap h + 2 ≤ h/40 := by
  filter_upwards [eventually_ge_atTop 1000000] with h a
  have b (n : ℕ) (p : 24≤n) : 240*(n+3) < 2^n := by
    induction n,p using Nat.le_induction with
    | base => decide
    | succ n _ ih => rw [pow_succ];omega
  have c := b (h/40-2) (by omega)
  have d : (6*h).log2 < h/40-2 := by
    by_contra! g
    have r := (Nat.pow_le_pow_right (by decide : 0<2) g).trans (Nat.log2_self_le (by omega : 6*h≠0))
    omega
  unfold gap;omega

theorem gate_range {q j : ℕ} (m : j∈Ico (q^2) ((q+1)^2)) (p : 1000000≤j) :
    j/20 ≤ gate q ∧ gate q ≤ j/10 := by
  obtain ⟨a,b⟩ := mem_Ico.mp m
  have v : 3≤q := by by_contra! t;nlinarith
  have r : j<2*q^2 := by nlinarith
  unfold gate;omega

theorem reaches {h b x : ℕ} (l : 1000000≤h) (g : gap h+2≤h/40) (a : h/20≤b)
    (v : x<2^(h+1)) (p : ¬exceptional h x) :
    ∃ t≤6*h, run x t≤2^b := by
  obtain ⟨t,s,u,_⟩ := ladder p 2000 (by omega)
  let d := 2000*(h/2048)
  have q := out s
  have c : x<2^d*2^(b-1) := by
    rw [← pow_add]
    exact v.trans_le (Nat.pow_le_pow_right (by decide) (by unfold d;omega))
  have y : t≤2^(b-1) := by
    have r : 6*h<2^(gap h) := Nat.lt_log2_self
    exact (show t≤6*h by omega).trans (r.le.trans (Nat.pow_le_pow_right (by decide) (by omega)))
  refine ⟨t,by omega,?_⟩
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos d)
  apply q.trans
  have f := Nat.mul_le_mul_right (2^d) y
  rw [mul_comm (2^(b-1)) (2^d)] at f
  rw [show (2:ℕ)^b=2^(b-1)+2^(b-1) by conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1≤b),pow_succ,mul_two]
      ,mul_add]
  exact Nat.add_le_add c.le f

theorem work {h b x : ℕ} (l : 1000000≤h) (g : gap h+2≤h/40) (a : h/20≤b)
    (v : b≤h/10) (s : x∈Good h) :
    ∃ t z, Landing (2^b) x z t ∧ t≤6*h ∧ h<odds x t ∧
      StripLandingCell.node h (span h b) z (odds x t) t x := by
  obtain ⟨s0,r⟩ := mem_filter.mp s
  obtain ⟨p,d⟩ := mem_filter.mp s0
  obtain ⟨c,i,_⟩ := mem_filter.mp p
  have f := mem_range.mp c
  rw [← pow_succ'] at f
  have k := reaches l g a f r
  let t := Nat.find k
  obtain ⟨w,u⟩ := Nat.find_spec k
  have e : Landing (2^b) x (run x t) t :=
    ⟨rfl,u,fun n y => lt_of_not_ge (fun j => Nat.find_min k y ⟨by unfold t at y;omega,j⟩)⟩
  have o := d 0 (by omega) t (u.trans (Nat.pow_le_pow_right (by decide) v))
  refine ⟨t,run x t,e,w,o,i,f,rfl,rfl,?_⟩
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos (gap h))
  rw [← mul_assoc,← pow_add,show gap h+span h b=b by unfold span;omega]
  have z := MobileOctaves.pay e 1
  rw [mul_one] at z
  exact z.trans (Nat.mul_le_mul_right _
    ((MobileTail.flat (2^b) x t).trans (w.trans (Nat.lt_log2_self (n:=6*h)).le)))
theorem cost (S : ℕ → Finset ℕ) (j : ℕ) :
    scaled S j ≤ 4*((S j).card:ℝ)/2^j := by
  have w := ForestLiveFloor.bound j
  unfold mass at w
  rw [← mul_div_assoc,le_div_iff₀ (by positivity),one_mul,pow_succ] at w
  have v : (2:ℝ)^j ≤ 4*((livePool j).card*(1+(j.sqrt:ℝ))) := by linarith
  have p : 0 < ((livePool j).card:ℝ)*(1+(j.sqrt:ℝ)) := by linarith [pow_pos (by norm_num : (0:ℝ)<2) j]
  unfold scaled
  rw [div_div,div_le_div_iff₀ p (by positivity)]
  exact (mul_le_mul_of_nonneg_left v (Nat.cast_nonneg (S j).card)).trans_eq (by ring)

theorem criterion : (∀ x, 0<x → Converges x) ↔ Summable (scaled Good) := by
  rw [IslandPortLowShare.criterion]
  constructor
  · intro a
    apply Summable.of_nonneg_of_le (fun _ => by unfold scaled;positivity) _ a
    intro h
    exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (Nat.cast_le.mpr
      (card_le_card (filter_subset _ _))) (by positivity)) (by positivity)
  intro a
  apply Summable.of_nonneg_of_le (fun _ => by unfold ratio;positivity) _ (a.add (paid.mul_left 4))
  intro h
  let U := (range (2*2^h)).filter (exceptional h)
  have s : kept h ⊆ Good h ∪ U := by
    intro x v
    by_cases b : exceptional h x
    · exact mem_union_right _ (mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp v).1).1,b⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨v,b⟩)
  have c : ((kept h).card:ℝ) ≤ (Good h).card+(U.card:ℝ) := by
    exact_mod_cast (card_le_card s).trans (card_union_le _ _)
  have u := cost (fun _ => U) h
  simp only [rate,StripLaw.count,ratio]
  rw [← mul_div_assoc]
  apply le_trans _ (add_le_add le_rfl u)
  unfold scaled
  rw [← add_div,← add_div]
  exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right c (by positivity)) (by positivity)
#print axioms large
#print axioms gate_range
#print axioms reaches
#print axioms work
#print axioms cost
#print axioms criterion
end
end StripGateClock
