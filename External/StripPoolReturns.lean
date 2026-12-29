-- Lean 4.30.0-rc2. A long near collision pays for many distinct odd states in a single shell.
import StripPoolLong
namespace StripPoolReturns
open GuardDualFuture ForestGateFamily GuardDualTable StripPoolAfter StripPoolClock
open StripNearTest StripPreSpan StripPoolCharge FloorVisits CrossScale Clock24 Finset
open GuardLinkTopWindow ForestLateList StripFuzzySpan StripPoolSample
noncomputable section
variable {n x y z v t u r s p q l m a b : ℕ}
open StripPoolLoss StripPoolShield StripPoolPhase StripPoolLong
def times (n x t j : ℕ) := (range t).filter fun i => run x i%2=1 ∧
  2^(height n+j)≤run x i ∧ run x i<2^(height n+j+1)
def nodes (n x t j : ℕ) := (times n x t j).image (run x)

theorem once (L : Landing (2^height n) x z t) {i j} (d : i<j) (e : j<t) : run x i≠run x j := by
  intro h
  have w : run x (i+(t-j))=z := by
    rw [shifted,h,←shifted,Nat.add_sub_of_le e.le,L.1]
  exact (L.2.2 _ (by omega : i+(t-j)<t)).not_ge (w.trans_le L.2.1)

theorem size (L : Landing (2^height n) x z t) (j : ℕ) :
    (nodes n x t j).card=(times n x t j).card := by
  apply card_image_of_injOn
  intro i h k g e
  rcases lt_trichotomy i k with l|l|l
  · exact (once L l (mem_range.mp (mem_filter.mp g).1) e).elim
  · exact l
  exact (once L l (mem_range.mp (mem_filter.mp h).1) e.symm).elim

theorem apart (L : Landing (2^height n) x z t) (R : Landing (2^height n) y v u)
    (d : z≠v) (j k : ℕ) : Disjoint (nodes n x t j) (nodes n y u k) := by
  apply disjoint_left.mpr
  intro w h g
  obtain ⟨i,i0,rfl⟩ := mem_image.mp h
  obtain ⟨r,r0,e⟩ := mem_image.mp g
  have l := (FloorVisits.label (r:=0) L (mem_range.mp (mem_filter.mp i0).1).le).1
  have m := (FloorVisits.label (r:=0) R (mem_range.mp (mem_filter.mp r0).1).le).1
  rw [e] at m
  rcases lt_trichotomy (t-i) (u-r) with h|h|h
  · exact (m.2.2 _ h).not_ge (l.1.trans_le l.2.1)
  · exact d (l.1.symm.trans ((congrArg (run (run x i)) h).trans m.1))
  exact (l.2.2 _ h).not_ge (m.1.trans_le m.2.1)

def denR (n j : ℕ) : ℝ := 3*2^(height n+j)
def share (j : ℕ) : ℝ := 1/(((j:ℝ)+1)*((j:ℝ)+2))
theorem total (s : ℕ) : ∑ j∈range s, share j = 1-1/((s:ℝ)+1) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [sum_range_succ,ih,share,Nat.cast_succ,show (s:ℝ)+1+1=(s:ℝ)+2 by ring]
    field_simp
    ring

theorem sumBound (L : Landing (2^height n) x z t) :
    ∃ s, toll x t ≤ ∑ j∈range s, ((nodes n x t j).card:ℝ)/denR n j := by
  let s := (range t).sup (fun i => Nat.log 2 (run x i))+1
  refine ⟨s,?_⟩
  let pay := fun i j => if i∈times n x t j then 1/denR n j else (0:ℝ)
  apply le_trans (b:=∑ i∈range t, ∑ j∈range s,pay i j)
  · apply sum_le_sum
    intro i I
    have hi := L.2.2 i (mem_range.mp I)
    have j0 := Nat.lt_pow_succ_log_self (by decide : 1<2) (run x i)
    have low := Nat.pow_log_le_self 2 (ne_of_gt ((Nat.zero_le _).trans_lt hi))
    let j := Nat.log 2 (run x i)-height n
    have h : height n+j=Nat.log 2 (run x i) := by
      have m := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (hi.trans j0)
      unfold j;omega
    have u : j∈range s := mem_range.mpr (Nat.lt_succ_of_le
      ((Nat.sub_le ..).trans (Finset.le_sup (f:=fun k => Nat.log 2 (run x k)) I)))
    apply le_trans _ (single_le_sum (f:=pay i) (fun k _ => by unfold pay denR;split <;>positivity) u)
    by_cases e : run x i%2=0
    · rw [if_pos e];unfold pay denR;split <;>positivity
    have f : i∈times n x t j := mem_filter.mpr ⟨I,by omega,by rw [h];exact low,by rw [h];exact j0⟩
    unfold pay
    rw [if_neg e,if_pos f,denR,h]
    apply one_div_le_one_div_of_le (by positivity)
    have w : (2:ℝ)^Nat.log 2 (run x i)≤run x i := by exact_mod_cast low
    linarith only [w]
  rw [sum_comm]
  apply sum_le_sum
  intro j _
  rw [size L j]
  unfold pay
  rw [←sum_filter]
  have e : (range t).filter (fun i => i∈times n x t j)=times n x t j :=
    filter_mem_eq_inter .. |>.trans (inter_eq_right.mpr (filter_subset ..))
  rw [e,sum_const,nsmul_eq_mul,mul_one_div]

def crowded (n x t : ℕ) := ∃ j : ℕ, 3*2^(height n+j) <
  (4*GuardLinkTopWindow.K n+1)*(j+1)*(j+2)*(nodes n x t j).card

theorem heavy (L : Landing (2^height n) x z t) (f : ¬cheap n x t) : crowded n x t := by
  obtain ⟨s,e⟩ := sumBound L
  by_contra! b
  unfold crowded at b
  push Not at b
  apply f
  unfold cheap
  apply (mul_le_mul_of_nonneg_left e (by positivity : (0:ℝ)≤(↑(4*GuardLinkTopWindow.K n : ℕ):ℝ)+1)).trans
  rw [mul_sum]
  apply le_trans (b:=∑ j∈range s,share j)
  · apply sum_le_sum
    intro j _
    unfold share denR
    rw [←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    have u : ((↑(4*GuardLinkTopWindow.K n : ℕ):ℝ)+1)*((j:ℝ)+1)*((j:ℝ)+2)*(nodes n x t j).card ≤
        3*(2:ℝ)^(height n+j) := by exact_mod_cast b j
    linarith only [u]
  rw [total];exact sub_le_self _ (by positivity)

theorem collision (S : Shield n z v)
    (L : Landing (2^height n) x z t) (R : Landing (2^height n) y v u)
    (a0 : p+odds y u ≤ q+odds x t+depth n) (b0 : q+odds x t ≤ p+odds y u+depth n)
    (h : shiftedClose n x y p q l m) : crowded n x t ∨ crowded n y u := by
  by_cases e : cheap n x t
  · exact Or.inr (heavy R (fun f => deny S L R a0 b0 e f h))
  exact Or.inl (heavy L e)
#print axioms apart
#print axioms sumBound
#print axioms collision
end
end StripPoolReturns
