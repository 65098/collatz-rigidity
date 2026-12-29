-- Lean 4.30.0-rc2. A small-ball bound on actual sources, not just covering numbers.
import IslandPortAdaptive
namespace IslandPortOnline
open IslandPortSubgrid IslandPortMulti DepthPacking IslandPortFrameCost Classical
noncomputable section
set_option exponentiation.threshold 6400

def gain (L : ℕ) := if L=64 then 39 else L-32

def Light (L B : ℕ) (E : ℕ → ℕ) (S : Finset ℕ) (P Q : ℕ → ℕ → ℕ) :=
  ∀ U ⊆ S, (∀ x∈U, ∀ y∈U, (∀ d<B, top P Q x d=top P Q y d) →
    ∀ d<B, x%2^(top P Q x d-L)=y%2^(top P Q x d-L) →
    |val E P Q x d-val E P Q y d|<1/2^L) → U.card*2^(gain L*B)<S.card

theorem extract {h L n : ℕ} {D : ℕ → ℕ} {T : Finset ℕ} {I J : ℕ → ℕ → ℕ}
    (p : Frame h L n D T I J) (big : 2^1024≤h) (lo : 64≤L) (hi : L≤1024) :
    ∃ B E S P Q, Grid h L B E S P Q ∧ S⊆T ∧ Light L B E S P Q := by
  have l : 0<L := by omega
  obtain ⟨B,E,S,P,Q,g,a,_,z⟩ := subgrid p l
  refine ⟨B,E,S,P,Q,g,a,?_⟩
  have u := count p l g.2.1 (by omega)
  have c : h+2≤B*(129*L) := by
    have := g.2.1
    rw [mul_right_comm 128,mul_assoc] at this
    rw [mul_left_comm B]
    omega
  intro U sub v
  have s : U ⊆ Finset.range (2^(h+1)) := by
    rw [pow_succ']
    intro x t
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (g.1 (sub t))).1).1).1
  obtain ⟨_,R,_,_,A,O⟩ := g
  have j := IslandPortAdaptive.multi (m:=0) (B:=B) (D:=E) (n:=B) (I:=P) (J:=Q) l s
    (by
      intro x t d e
      obtain ⟨b,c,q,r,_⟩ := A x (sub t) d e
      exact ⟨b,c,by omega,by omega⟩) (fun x t => O x (sub t))
    (by
      intro x t
      have e : good P Q L x B=Finset.range B := by
        apply Finset.filter_true_of_mem
        intro d r
        exact (A x (sub t) d (Finset.mem_range.mp r)).2.2.2.2
      rw [e,Finset.card_range])
    0 (by simp [Nat.mod_one]) (by omega) ({0}:Finset ℕ) (fun _ => 0) (by simp)
    (fun x t y r _ all d q _ bit => v x t y r all d q bit)
  rw [zero_add,Finset.card_singleton,one_mul] at j
  let t := if L=64 then 15 else 19
  let b := if L=64 then 1 else 4
  have small : 387*L≤2^t := by unfold t;split <;> omega
  have poly : 256*(h+1)^2≤2^(b*B) := by
    unfold b;split
    · rename_i eq
      subst L
      rw [one_mul]
      calc
        _ ≤ 256*(8192*(B+1))^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
        _ = 2^34*(B+1)^2 := by ring
        _ ≤ 2^40*(B+1)^3 := Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right (Nat.succ_pos _) (by decide))
        _ ≤ _ := StripSpan.cubic B (by omega)
    exact IslandPortFixed.poly big R hi
  have K : (h+2).choose B ≤ 2^(t*B) := by
    have b := IslandPortBitCost.clocks c
    push_cast at b
    rw [← mul_assoc,show (3:ℝ)*129=387 by norm_num] at b
    rw [pow_mul]
    exact (show (h+2).choose B≤(387*L)^B by exact_mod_cast b).trans
      (Nat.pow_le_pow_left small _)
  have y := p.2.1.trans_le (Nat.mul_le_mul_left _ z)
  have V := j.trans (Nat.mul_le_mul_right _ K)
  have W := Nat.mul_le_mul poly (Nat.pow_le_pow_right (by decide : 0<2) u)
  apply Nat.lt_of_mul_lt_mul_right (a:=2^h)
  have fee : t*B+(b*B+9*B)≤(L-gain L)*B := by
    unfold t b gain;split
    · subst L;omega
    rw [show L-(L-32)=32 by omega];omega
  have gL : gain L≤L := by unfold gain;split <;> omega
  by_cases m : U.card=0
  · have : 0<S.card := Nat.pos_of_ne_zero (by intro e;rw [e,mul_zero,mul_zero] at y;exact Nat.not_lt_zero _ y)
    rw [m,zero_mul,zero_mul];positivity
  apply Nat.lt_of_mul_lt_mul_right (a:=2^((L-gain L)*B))
  calc
    _ = U.card*2^(B*L)*2^h := by
      rw [mul_right_comm _ (2^h),mul_assoc U.card,← pow_add,← add_mul,Nat.add_sub_of_le gL,mul_comm L B]
    _ ≤ 2^(t*B)*2^(h+1)*2^h := Nat.mul_le_mul_right _ V
    _ < 2^(t*B)*2^(h+1)*(128*(h+1)^2*(2^n*S.card)) :=
      Nat.mul_lt_mul_of_pos_left y (by positivity)
    _ = (S.card*2^h)*(2^(t*B)*(256*(h+1)^2*2^n)) := by rw [pow_succ 2 h];ring
    _ ≤ _ := by
      apply Nat.mul_le_mul_left
      apply (Nat.mul_le_mul_left _ W).trans
      rw [← pow_add,← pow_add];exact Nat.pow_le_pow_right (by decide) (by omega)
#print axioms extract
end
end IslandPortOnline
