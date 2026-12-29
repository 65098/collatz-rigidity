-- Lean 4.30.0-rc2. Joint resolution per retained frame, including the cost of selecting a mask.
import IslandPortSubgrid
namespace IslandPortFrameCost
open IslandPortSubgrid IslandPortMulti DepthPacking Classical
noncomputable section
variable {h L n B : ℕ} {D : ℕ → ℕ} {T : Finset ℕ} {I J : ℕ → ℕ → ℕ}
theorem count (p : Frame h L n D T I J) (l : 0<L) (a : h≤128*L*B) (w : 0<h) :
    n≤9*B := by
  have r : 0<B := Nat.pos_of_ne_zero (by intro z;rw [z,mul_zero] at a;omega)
  obtain ⟨_,_,_,s,o,_⟩ := p
  cases n with
  | zero => omega
  | succ k =>
    have m (d) (v : d≤k) : D 0+d*L≤D d := by
      induction d with
      | zero => simp
      | succ d ih =>
        have := o d (by omega) (d+1) (by omega) (by omega)
        rw [Nat.succ_mul];have := ih (by omega);omega
    have e := Finset.mem_Icc.mp (s 0 (by omega))
    have f := Finset.mem_Icc.mp (s k (by omega))
    have t := m k le_rfl
    rw [mul_right_comm 128] at a
    have b : k < 8*B+1 := by
      apply Nat.lt_of_mul_lt_mul_right (a:=L)
      rw [Nat.add_mul,one_mul,mul_assoc]
      rw [mul_assoc] at a
      omega
    omega

def need (h L B : ℕ) (D : ℕ → ℕ) (T : Finset ℕ) (I J : ℕ → ℕ → ℕ) :=
  ∀ (Y : Finset (ℕ → ℝ)) (f : ℕ → ℕ → ℝ), (∀ x∈T, f x∈Y) →
    (∀ x∈T, ∀ d<B, val D I J x d ∈ Set.Ico (f x d) (f x d+1/2^L)) →
    2^(B*L) < 256*(h+1)^2*Y.card*(198144*L)^B

theorem extract (p : Frame h L n D T I J) (l : 0<L) (w : 128<h) :
    ∃ B E S P Q, Grid h L B E S P Q ∧ S⊆T ∧ need h L B E S P Q := by
  obtain ⟨B,E,S,P,Q,g,a,_,z⟩ := subgrid p l
  refine ⟨B,E,S,P,Q,g,a,?_⟩
  have u := count p l g.2.1 (by omega)
  have c : h+2≤B*(129*L) := by
    have := g.2.1
    rw [mul_right_comm 128,mul_assoc] at this
    rw [mul_left_comm B]
    omega
  intro Y f m v
  have s : S ⊆ Finset.range (2^(h+1)) := by
    rw [pow_succ']
    intro x t
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (g.1 t)).1).1).1
  obtain ⟨_,R,_,_,A,O⟩ := g
  have j := IslandPortClockSet.multi (m:=0) (B:=B) (D:=E) (n:=B) (I:=P) (J:=Q) l s
    (by
      intro x t d e
      obtain ⟨b,c,q,r,_⟩ := A x t d e
      exact ⟨b,c,by omega,by omega⟩) O
    (by
      intro x t
      have e : good P Q L x B=Finset.range B := by
        apply Finset.filter_true_of_mem
        intro d r
        exact (A x t d (Finset.mem_range.mp r)).2.2.2.2
      rw [e,Finset.card_range])
    0 (by simp [Nat.mod_one]) (by omega) Y f m (by
      intro x t y r e d q _ _
      have X := v x t d q
      have Z := v y r d q
      rw [e] at X
      rw [abs_lt];constructor <;> linarith [X.1,X.2,Z.1,Z.2])
  rw [zero_add] at j
  have K : (h+2).choose B ≤ (387*L)^B := by
    have b := IslandPortBitCost.clocks c
    push_cast at b
    rw [← mul_assoc,show (3:ℝ)*129=387 by norm_num] at b
    exact_mod_cast b
  have y := p.2.1.trans_le (Nat.mul_le_mul_left _ z)
  apply Nat.lt_of_mul_lt_mul_left (a:=2^h)
  calc
    _ < _ := Nat.mul_lt_mul_of_pos_right y (Nat.two_pow_pos (B*L))
    _ = 128*(h+1)^2*2^n*(S.card*2^(B*L)) := by ring
    _ ≤ 128*(h+1)^2*2^(9*B)*(Y.card*(387*L)^B*2^(h+1)) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) u))
        (j.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ K)))
    _ = _ := by rw [pow_mul 2 9,pow_succ 2 h,show 198144*L=2^9*(387*L) by ring,mul_pow (2^9)];ring
#print axioms extract
end
end IslandPortFrameCost
