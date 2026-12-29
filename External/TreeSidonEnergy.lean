import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-! Multiplicative energy outside the diagonal. The only arithmetic input
is cancellation in the positive integers and the Sidon property below X. -/
namespace TreeSidonEnergy
open Finset
noncomputable section
variable {S : Finset ℕ} {w : ℕ → ℝ} {X : ℕ} {δ : ℝ}

def paired (a b c d : ℕ) := (a=c ∧ b=d) ∨ (a=d ∧ b=c)

def Sidon (S : Finset ℕ) (X : ℕ) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S,
    a≤X → b≤X → c≤X → d≤X → a*b=c*d → paired a b c d

open scoped Classical in
def energy (S : Finset ℕ) (w : ℕ → ℝ) : ℝ :=
  ∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, ∑ d ∈ S,
    if a*b=c*d ∧ ¬paired a b c d then w a*w b*w c*w d else 0

def fee (δ : ℝ) (w : ℕ → ℝ) (a b c d : ℕ) :=
  if a*b=c*d then δ*w a*w b*w c else 0

theorem row (p : ∀ x ∈ S, 0<x) (h : ∀ x ∈ S, 0 ≤ w x) (u : 0 ≤ δ)
    {a b c : ℕ} (r : a ∈ S) (s : b ∈ S) (t : c ∈ S) :
    (∑ d ∈ S, fee δ w a b c d) ≤ δ*w a*w b*w c := by
  by_cases e : ∃ d ∈ S, a*b=c*d
  · obtain ⟨d,m,v⟩ := e
    rw [sum_eq_single_of_mem d m]
    · simp [fee,v]
    intro j _ ne
    exact if_neg (fun f => ne (Nat.eq_of_mul_eq_mul_left (p c t) (f.symm.trans v)))
  rw [sum_eq_zero (f:=fee δ w a b c) (fun d m => if_neg (fun f => e ⟨d,m,f⟩))]
  exact mul_nonneg (mul_nonneg (mul_nonneg u (h a r)) (h b s)) (h c t)

theorem total (p : ∀ x ∈ S, 0<x) (h : ∀ x ∈ S, 0 ≤ w x) (u : 0 ≤ δ) :
    (∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, ∑ d ∈ S, fee δ w a b c d) ≤
      δ * (∑ x ∈ S, w x)^3 := by
  apply le_trans (b:=∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, δ*w a*w b*w c)
  · exact sum_le_sum fun _ r => sum_le_sum fun _ s => sum_le_sum fun _ t => row p h u r s t
  simp only [← mul_sum, ← sum_mul]
  exact le_of_eq (by ring)

theorem exchange (S : Finset ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℝ) :
    (∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, ∑ d ∈ S, f c d a b) =
     ∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, ∑ d ∈ S, f a b c d := by
  have t := sum_comm (s:=S ×ˢ S) (t:=S ×ˢ S)
    (f:=fun p q => f q.1 q.2 p.1 p.2)
  simpa only [sum_product] using t

theorem bound (p : ∀ x ∈ S, 0<x) (h : ∀ x ∈ S, 0 ≤ w x) (u : 0 ≤ δ)
    (s : Sidon S X) (t : ∀ x ∈ S, X<x → w x ≤ δ) :
    energy S w ≤ 4*δ*(∑ x ∈ S, w x)^3 := by
  classical
  have z := total p h u
  have r : (∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, ∑ d ∈ S, fee δ w a b d c) ≤
      δ * (∑ x ∈ S, w x)^3 := by
    apply le_trans _ z
    exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => le_of_eq sum_comm
  have v := (exchange S (fee δ w)).trans_le z
  have q := (exchange S (fun a b c d => fee δ w a b d c)).trans_le r
  have f := add_le_add (add_le_add z r) (add_le_add v q)
  rw [←show (δ*(∑ x ∈ S, w x)^3+δ*(∑ x ∈ S, w x)^3)+
      (δ*(∑ x ∈ S, w x)^3+δ*(∑ x ∈ S, w x)^3)=4*δ*(∑ x ∈ S, w x)^3 by ring]
  apply le_trans _ f
  simp only [energy,←sum_add_distrib]
  refine sum_le_sum fun a ha => sum_le_sum fun b hb =>
    sum_le_sum fun c hc => sum_le_sum fun d hd => ?_
  have pa := h a ha
  have pb := h b hb
  have pc := h c hc
  have pd := h d hd
  unfold fee
  split
  · rename_i e
    obtain ⟨eq,ne⟩ := e
    rw [if_pos eq,if_pos (by rw [Nat.mul_comm d c];exact eq),if_pos eq.symm,
      if_pos (by rw [Nat.mul_comm b a];exact eq.symm)]
    have m : X<a ∨ X<b ∨ X<c ∨ X<d := by
      by_contra! l
      exact ne (s a ha b hb c hc d hd l.1 l.2.1 l.2.2.1 l.2.2.2 eq)
    have x : 0 ≤ δ*w a*w b*w c := by positivity
    have y : 0 ≤ δ*w a*w b*w d := by positivity
    have i : 0 ≤ δ*w c*w d*w a := by positivity
    have j : 0 ≤ δ*w c*w d*w b := by positivity
    rcases m with l|l|l|l
    · linarith only [x,y,i,mul_le_mul_of_nonneg_right (t a ha l) (show 0 ≤ w c*w d*w b by positivity)]
    · linarith only [x,y,j,mul_le_mul_of_nonneg_right (t b hb l) (show 0 ≤ w c*w d*w a by positivity)]
    · linarith only [x,i,j,mul_le_mul_of_nonneg_right (t c hc l) (show 0 ≤ w a*w b*w d by positivity)]
    · linarith only [y,i,j,mul_le_mul_of_nonneg_right (t d hd l) (show 0 ≤ w a*w b*w c by positivity)]
  split_ifs <;> positivity

#print axioms bound
end
end TreeSidonEnergy
