import StreamLimit
namespace StreamWindow
open Finset Classical StreamTransfer StreamClock StreamPush SyracuseSmooth RapidWeights
noncomputable section
variable {M H d m : ℕ} {Z : Finset ℕ} {P : ℕ → Prop}

structure Window (M H m : ℕ) : Prop where
  pos : 0<M
  param : 1 ≤ m
  large : 5000*m ≤ M.log2
  lower : 2^(4*m+5) ≤ H
  upper : H < low M.log2 m

theorem target (p : 1≤m) (l : 2^(4*m+5) ≤ H) (g : Z ⊆ targets H) :
    amount Z ≤ 8*3^m*((Z.card:ℝ)/H) + 8*err m := by
  let b := H.log2
  have v := (Nat.two_pow_pos _).trans_le l
  have y : 4*m+5 ≤ b := (Nat.le_log2 v.ne').mpr l
  have lowH : 2^b ≤ H := Nat.log2_self_le v.ne'
  have highH : H < 2^(b+1) := Nat.lt_log2_self
  let A := Z ∩ shell (b-1)
  let B := Z ∩ shell b
  have s : Z ⊆ A ∪ B := by
    intro x u
    obtain ⟨a,c⟩ := mem_Icc.mp (g u)
    have j : 2^(b-1)*2=2^b := by rw [←pow_succ,Nat.sub_add_cancel (by omega)]
    by_cases h : x<2^b
    · exact mem_union_left _ (mem_inter.mpr ⟨u,mem_Ico.mpr
        ⟨by omega,by rw [Nat.sub_add_cancel (by omega : 1 ≤ b)];exact h⟩⟩)
    exact mem_union_right _ (mem_inter.mpr ⟨u,mem_Ico.mpr ⟨by omega,by omega⟩⟩)
  have f (i : ℕ) (r : b-1 ≤ i) (q : 8 ≤ i) :
      amount (Z ∩ shell i) ≤ 4*3^m*((Z.card:ℝ)/H) + 4*err m := by
    apply (StreamFlow.ends q (show Z ∩ shell i ⊆ shell i from inter_subset_right) p).trans
    have d : H ≤ 4*2^i := by
      rw [show (4:ℕ)=2^2 by decide,←pow_add]
      exact highH.le.trans (Nat.pow_le_pow_right (by decide) (by omega))
    have a : ((Z ∩ shell i).card:ℝ)/2^i ≤ 4*((Z.card:ℝ)/H) := by
      rw [←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
      have w := Nat.mul_le_mul (card_le_card (show Z ∩ shell i ⊆ Z from inter_subset_left)) d
      exact_mod_cast (show (Z ∩ shell i).card*H ≤ 4*Z.card*2^i by linarith only [w])
    linarith only [mul_le_mul_of_nonneg_left a (by positivity : (0:ℝ)≤3^m)]
  apply ((mono s).trans (join A B)).trans
  unfold A B
  linarith only [f (b-1) le_rfl (by omega),f b (by omega) (by omega)]

theorem shellBill (w : Window M H m) (z : Z ⊆ targets H)
    (h : ∀ x, P x → H<x) (g : ∀ x, P x → P (CrossScale.T x) ∨ CrossScale.T x ∈ Z)
    (a : M.log2 ≤ d) :
    ((starts P d).card:ℝ)/2^d ≤ error m +
      16000*m*(8*3^m*((Z.card:ℝ)/H) + 8*err m + StreamCost.tail m) := by
  have p := w.param
  have l := w.lower
  have q : ∀ x, P x → 2^(4*m) ≤ x := fun x v =>
    (Nat.pow_le_pow_right (by decide) (by omega)).trans (l.trans (h x v).le)
  have u : ∀ y ∈ Z, 0<y := by
    intro y v
    have := (mem_Icc.mp (z v)).1
    have := Nat.two_pow_pos (4*m+5)
    omega
  have s : ∀ y ∈ Z, y < low d m := fun y v =>
    ((mem_Icc.mp (z v)).2.trans_lt w.upper).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  apply (transfer p (w.large.trans a) p q u g s).trans
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add (target p l z) le_rfl) (by positivity))

def block (P : ℕ → Prop) (M : ℕ) := (Ico M (2*M)).filter P

theorem plain (p : 0<M) {c : ℝ} (f : ∀ d, M.log2 ≤ d → ((starts P d).card:ℝ)/2^d ≤ c) :
    ((block P M).card:ℝ)/M ≤ 3*c := by
  let d := M.log2
  have s : block P M ⊆ starts P d ∪ starts P (d+1) := by
    intro x u
    obtain ⟨a,b⟩ := mem_filter.mp u
    obtain ⟨r,l⟩ := mem_Ico.mp a
    have t : 2^d ≤ M := Nat.log2_self_le p.ne'
    have j : M < 2^(d+1) := Nat.lt_log2_self
    rw [pow_succ] at j
    by_cases q : x < 2^(d+1)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,q⟩,b⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨mem_Ico.mpr
      ⟨by omega,by rw [pow_succ,pow_succ];omega⟩,b⟩)
  have v : ((block P M).card:ℝ) ≤ (starts P d).card + ((starts P (d+1)).card:ℝ) := by
    exact_mod_cast (card_le_card s).trans (card_union_le ..)
  have a := (div_le_iff₀ (by positivity : (0:ℝ)<2^d)).mp (f d le_rfl)
  have b := (div_le_iff₀ (by positivity : (0:ℝ)<2^(d+1))).mp (f (d+1) (by unfold d;omega))
  rw [pow_succ] at b
  have u : 0≤c := (show (0:ℝ) ≤ (starts P d).card/2^d by positivity).trans (f d le_rfl)
  have j : (2:ℝ)^d ≤ M := by exact_mod_cast Nat.log2_self_le p.ne'
  rw [div_le_iff₀ (by positivity)]
  linarith only [v,a,b,mul_le_mul_of_nonneg_left j u]

theorem estimate (w : Window M H m) (z : Z ⊆ targets H)
    (h : ∀ x, P x → H<x) (g : ∀ x, P x → P (CrossScale.T x) ∨ CrossScale.T x ∈ Z) :
    ((block P M).card:ℝ)/M ≤ StreamLimit.fare m + StreamLimit.factor m*((Z.card:ℝ)/H) := by
  apply (plain w.pos (fun _ a => shellBill w z h g a)).trans
  unfold StreamLimit.factor
  linarith only [StreamLimit.bound w.param,show 0 ≤ (m:ℝ)*3^m*((Z.card:ℝ)/H) by positivity]
#print axioms estimate
end
end StreamWindow
