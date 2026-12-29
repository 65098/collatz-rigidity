import StreamClock
namespace StreamRare
open Finset Classical CrossScale StreamClock StreamPush StreamEdge StreamMix SyracuseSmooth
open IslandPortRatioFutureTail
noncomputable section
variable {d m b : ℕ} {S : Finset ℕ}

def loss (m : ℕ) : ℝ := 4*(3/16:ℝ)^m + 4*err m
def costAll (m : ℕ) : ℝ := (2040*m+1:ℝ)*loss m

theorem frac (b m : ℕ) (v : S.card*2^(4*m) ≤ 2*2^(b+1)) :
    (S.card:ℝ)/2^b ≤ 4/16^m := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  rw [pow_mul,pow_succ 2 b] at v
  exact_mod_cast (show S.card*16^m ≤ 4*2^b by norm_num at v;linarith only [v])

theorem slice (p : 1≤m) (a : 5000*m ≤ d) (w : d-2020*m ≤ b)
    (g : S ⊆ shell b) (u : S ⊆ rare (2000*m) (low d m) (high d m)) :
    amount S ≤ loss m := by
  have h : S ⊆ bad (b+1) (2000*m) (2^(4*m)) := by
    intro x v
    obtain ⟨j,r⟩ := mem_filter.mp (u v)
    by_contra f
    exact r.not_gt (drop p a (mem_range.mp j) (late (g v) f))
  have y := (Nat.mul_le_mul_right _ (card_le_card h)).trans
    (cost (b+1) (2000*m) (2^(4*m)) (by omega) (Nat.two_pow_pos _))
  apply (StreamFlow.ends (by omega : 8≤b) g p).trans
  unfold loss
  rw [div_pow]
  apply add_le_add _ le_rfl
  exact (mul_le_mul_of_nonneg_left (frac b m y) (by positivity : (0:ℝ)≤3^m)).trans (by exact le_of_eq (by ring))

theorem rangeOf {x : ℕ} (a : 5000*m ≤ d) (u : x ∈ rare (2000*m) (low d m) (high d m)) :
    0<x ∧ x.log2 ∈ Icc (d-2020*m) (d+20*m) := by
  obtain ⟨v,h⟩ := mem_filter.mp u
  have j : 2^(d-2020*m) ≤ x := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos (2000*m))
    rw [←pow_add,show 2000*m+(d-2020*m)=d-20*m by omega]
    exact h.trans (grow ..).1
  have q := (Nat.two_pow_pos _).trans_le j
  have e := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    ((Nat.log2_self_le q.ne').trans_lt (mem_range.mp v))
  unfold high at e
  exact ⟨q,mem_Icc.mpr ⟨(Nat.le_log2 q.ne').mpr j,by omega⟩⟩

theorem upper (p : 1≤m) (a : 5000*m ≤ d) :
    amount (rare (2000*m) (low d m) (high d m)) ≤ costAll m := by
  let S := rare (2000*m) (low d m) (high d m)
  let B := Icc (d-2020*m) (d+20*m)
  have f : ∀ x ∈ S, x.log2 ∈ B := fun _ v => (rangeOf a v).2
  unfold amount
  rw [←sum_fiberwise_of_maps_to (g:=Nat.log2) (t:=B) f]
  apply le_trans (b:=∑ _b ∈ B, loss m)
  · apply sum_le_sum
    intro b v
    apply slice p a (mem_Icc.mp v).1 _ (filter_subset ..)
    intro x u
    obtain ⟨r,l⟩ := mem_filter.mp u
    rw [←l]
    exact row (rangeOf a r).1
  rw [sum_const,nsmul_eq_mul,show B.card=2040*m+1 by unfold B;rw [Nat.card_Icc];omega]
  unfold costAll;push_cast;exact le_rfl

def localMass (m x : ℕ) := rho m x / x

theorem localRow (p : 1≤m) (w : 8*m ≤ b) (g : S ⊆ shell b) :
    ∑ x ∈ S, localMass m x ≤ amount S + 4*err m := by
  let s := b/4+2
  have e : 3^s ≤ 2^(b+1) := by
    apply (Nat.pow_le_pow_left (by decide : 3 ≤ 2^2) s).trans
    rw [←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by unfold s;omega)
  have h := compare e (fun x v => (mem_Ico.mp (g v)).2.le) p (by unfold s;omega)
  rw [←sub_le_iff_le_add',amount,←sum_sub_distrib]
  have f (x) (v : x ∈ S) : localMass m x - mass x ≤ |rho s x-rho m x|/(2:ℝ)^b := by
    have u : depth x=s := by rw [depth,band,logarithm (g v)]
    rw [localMass,mass,u,←sub_div]
    apply (div_le_div_of_nonneg_right (show rho m x-rho s x ≤ |rho s x-rho m x| by
      rw [abs_sub_comm];exact le_abs_self _) (by positivity : (0:ℝ)≤x)).trans
    exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (by exact_mod_cast (mem_Ico.mp (g v)).1)
  apply (sum_le_sum f).trans
  rw [←sum_div,div_le_iff₀ (by positivity)]
  rw [pow_succ] at h
  linarith only [h]
theorem localBound (p : 1≤m) (a : 5000*m ≤ d) (g : S ⊆ Ico (low d m) (high d m)) :
    ∑ x ∈ S, localMass m x ≤ amount S + (40*m+1:ℝ)*(4*err m) := by
  let B := Icc (d-20*m) (d+20*m)
  have j (x) (v : x ∈ S) : 0<x ∧ x.log2 ∈ B := by
    obtain ⟨u,w⟩ := mem_Ico.mp (g v)
    have h := (Nat.two_pow_pos _).trans_le u
    have l := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp ((Nat.log2_self_le h.ne').trans_lt w)
    unfold high at l
    exact ⟨h,mem_Icc.mpr ⟨(Nat.le_log2 h.ne').mpr u,by omega⟩⟩
  have f : ∀ x ∈ S, x.log2 ∈ B := fun _ v => (j _ v).2
  have r : (40*m+1:ℝ)*(4*err m) = ∑ _b ∈ B, 4*err m := by
    rw [sum_const,nsmul_eq_mul,show B.card=40*m+1 by unfold B;rw [Nat.card_Icc];omega]
    push_cast; rfl
  unfold amount
  rw [r,←sum_fiberwise_of_maps_to (g:=Nat.log2) (t:=B) f,
    ←sum_fiberwise_of_maps_to (g:=Nat.log2) (t:=B) f mass,←sum_add_distrib]
  apply sum_le_sum
  intro b v
  have := (mem_Icc.mp v).1
  apply localRow p (by omega : 8*m ≤ b)
  intro x u
  obtain ⟨l,h⟩ := mem_filter.mp u
  rw [←h]
  exact row (j x l).1
#print axioms upper
#print axioms localBound
end
end StreamRare
