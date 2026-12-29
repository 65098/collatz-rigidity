import ScaleGoal
namespace RimJump
open Finset Classical CrossScale StreamClock StreamRare StreamPush FluxExcursion
noncomputable section
variable {d m b N : ℕ} {S : Finset ℕ}

def jump (d m N : ℕ) := (range (low d m)).filter fun x =>
  ∃ i ≤ 2000*m, N ≤ run x i

theorem span (a : 5000*m ≤ d) (n : 2^d ≤ N) {x : ℕ} (u : x ∈ jump d m N) :
    0<x ∧ x.log2 ∈ Ico (d-2000*m) (d-20*m) := by
  obtain ⟨v,i,j,r⟩ := mem_filter.mp u
  have l : 2^(d-2000*m) ≤ x := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos (2000*m))
    rw [←pow_add,Nat.add_sub_of_le (by omega)]
    exact ((n.trans r).trans (grow ..).1).trans
      (Nat.mul_le_mul_right x (Nat.pow_le_pow_right (by decide) j))
  have q := (Nat.two_pow_pos _).trans_le l
  have g := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    ((Nat.log2_self_le q.ne').trans_lt (mem_range.mp v))
  exact ⟨q,mem_Ico.mpr ⟨(Nat.le_log2 q.ne').mpr l,g⟩⟩

theorem layer (p : 1≤m) (a : 5000*m ≤ d) (n : 2^d ≤ N)
    (w : b ∈ Ico (d-2000*m) (d-20*m)) (g : S ⊆ shell b) (r : S ⊆ jump d m N) :
    amount S ≤ loss m := by
  obtain ⟨l,h⟩ := mem_Ico.mp w
  have f : S ⊆ peaks (2^(4*m)) (b+1) := by
    intro x u
    obtain ⟨v,i,j,e⟩ := mem_filter.mp (r u)
    obtain ⟨q,y⟩ := mem_Ico.mp (g u)
    have z := (Nat.two_pow_pos _).trans_le q
    by_contra t
    have o : x ∈ Ico 1 (1+2^(b+1)) := mem_Ico.mpr ⟨z,by omega⟩
    have c := safePath o t (show i ≤ b+1 by omega)
    have k : 2*2^(4*m)*2^(b+1) < 2^d := by
      rw [←pow_succ',←pow_add]
      exact Nat.pow_lt_pow_right (by decide) (by omega)
    exact k.not_ge ((n.trans e).trans c)
  have y := (Nat.mul_le_mul_left _ (card_le_card f)).trans (maximal ..)
  rw [mul_comm] at y
  have u := frac b m (y.trans (by omega : 2^(b+1) ≤ 2*2^(b+1)))
  apply (StreamFlow.ends (by omega : 8≤b) g p).trans
  unfold loss
  rw [div_pow]
  apply add_le_add _ le_rfl
  exact (mul_le_mul_of_nonneg_left u (by positivity : (0:ℝ)≤3^m)).trans (by exact le_of_eq (by ring))

theorem total (p : 1≤m) (a : 5000*m ≤ d) (n : 2^d ≤ N) :
    amount (jump d m N) ≤ costAll m := by
  let S := jump d m N
  let B := Ico (d-2000*m) (d-20*m)
  have f : ∀ x ∈ S, x.log2 ∈ B := fun _ v => (span a n v).2
  unfold amount
  rw [←sum_fiberwise_of_maps_to (g:=Nat.log2) (t:=B) f]
  apply le_trans (b:=∑ _b ∈ B, loss m)
  · apply sum_le_sum
    intro b v
    apply layer p a n v _ (filter_subset ..)
    intro x u
    obtain ⟨r,l⟩ := mem_filter.mp u
    rw [←l]
    exact row (span a n r).1
  rw [sum_const,nsmul_eq_mul]
  have e : B.card ≤ 2040*m+1 := by unfold B;rw [Nat.card_Ico];omega
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast e)
    (by unfold loss SyracuseSmooth.err SyracuseSmooth.C;positivity)
#print axioms total
end
end RimJump
