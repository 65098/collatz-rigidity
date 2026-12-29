-- Lean 4.19 / 4.30-rc2. Simultaneous high-weight count and quadratic tail.
import GuardedCount
namespace GuardedWeight
open GuardedCount CrossScale Clock24 StableEntry OddCharge WordCover
open PrimitiveRoots TripleAverage Classical

-- W_i/R is bounded by 3^q/(2^s*z), z the actual first meeting site.
def Billed (m R : Nat) (Y S W : Nat → Nat) :=
  ∀ i<m, W i*top (Y i) (S i) ≤ R*3^(odds (Y i) (S i))

theorem point {m R : Nat} {Y S W : Nat → Nat} (p : Billed m R Y S W) {i : Nat}
    (l : i<m) : W i*Y i≤R := by
  have u := Nat.le_trans (Nat.mul_le_mul_left (W i) (ordered (Y i) (S i))) (p i l)
  unfold base at u
  rw [Nat.mul_comm (3^_) (Y i),← Nat.mul_assoc] at u
  exact Nat.le_of_mul_le_mul_right u (Nat.pow_pos (by decide))

theorem heavy {a m R B : Nat} {Y S T W : Nat → Nat} (g : Guard a a)
    (p : Table a m Y S T) (b : Billed m R Y S W) (lo : a≤B) (range : 3*B+1<4*a) :
    tally (fun i => R<W i*(B+1)) m ≤ 4*((B-a)/36+1) := by
  apply Nat.le_trans _ (count p g range lo)
  unfold tally
  apply HubVariance.mono
  intro i l
  by_cases h : R<W i*(B+1)
  · have z : Y i≤B := Nat.le_of_not_gt fun f =>
      Nat.not_lt_of_ge (Nat.le_trans (Nat.mul_le_mul_left _ f) (point b l)) h
    simp [bit,z,h]
  · simp [bit,h]

def square (Y W : Nat → Nat) (B i : Nat) :=
  if B≤Y i then W i*W i else 0

theorem piece {a m R : Nat} {Y S T W : Nat → Nat} (p : Table a m Y S T)
    (b : Billed m R Y S W) (B : Nat) :
    B*B*bill (fun i => if Y i=B then W i*W i else 0) m≤R*R := by
  have u (n : Nat) (l : n≤m) (e : ∀ i<n, Y i≠B) :
      bill (fun i => if Y i=B then W i*W i else 0) n=0 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [bill,if_neg (e n (by omega)),ih (by omega) (fun i h => e i (by omega))]
  suffices h : ∀ n≤m, B*B*bill (fun i => if Y i=B then W i*W i else 0) n≤R*R from
    h m (Nat.le_refl _)
  intro n l
  induction n with
  | zero => simp [bill]
  | succ n ih =>
    rw [bill]
    split
    next e =>
      rw [u n (by omega) (fun i h v => Nat.ne_of_lt h
        (injective p (by omega : i<m) (by omega : n<m) (v.trans e.symm))),Nat.zero_add]
      have z := point b (by omega : n<m)
      rw [e,Nat.mul_comm] at z
      rw [Nat.mul_mul_mul_comm]
      exact Nat.mul_le_mul z z
    · rw [Nat.add_zero];exact ih (by omega)

theorem tail {a m R : Nat} {Y S T W : Nat → Nat} (p : Table a m Y S T)
    (b : Billed m R Y S W) (B : Nat) :
    B*bill (square Y W (B+1)) m≤R*R := by
  have h : ∃ H, ∀ i<m, Y i<H := by
    clear p b
    induction m with
    | zero => exact ⟨0,by intro;omega⟩
    | succ m ih =>
      obtain ⟨H,h⟩ := ih
      refine ⟨H+Y m+1,?_⟩
      intro i l
      by_cases t : i=m
      · subst i;omega
      have := h i (by omega);omega
  obtain ⟨H,h⟩ := h
  suffices v : ∀ n B, H≤B+n+1 → B*bill (square Y W (B+1)) m≤R*R from
    v H B (by omega)
  intro n
  induction n with
  | zero =>
    intro B l
    have z : bill (square Y W (B+1)) m=0 := by
      apply Eq.trans _ (Competition.empty m)
      apply Competition.sumEq
      intro i f
      have := h i f
      simp [square,show ¬B+1≤Y i by omega]
    rw [z];omega
  | succ n ih =>
    intro B l
    have a0 : bill (square Y W (B+1)) m =
        bill (fun i => if Y i=B+1 then W i*W i else 0) m + bill (square Y W (B+2)) m := by
      rw [← TripleAverage.add]
      apply Competition.sumEq
      intro i _
      unfold square
      split <;> split <;> split <;> omega
    have u := Nat.mul_le_mul_left B (ih (B+1) (by omega))
    have z := piece p b (B+1)
    apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos B)
    rw [a0,Nat.mul_add,Nat.mul_add,Nat.mul_left_comm (B+1) B (bill (square _ _ _) _),
      Nat.succ_mul B (R*R)]
    have y := Nat.le_trans (Nat.mul_le_mul_left (B+1)
      (Nat.mul_le_mul_right (bill (fun i => if Y i=B+1 then W i*W i else 0) m) (Nat.le_succ B)))
      (by rw [← Nat.mul_assoc];exact z)
    rw [Nat.add_comm (B*(R*R))];exact Nat.add_le_add y u
#print axioms heavy
#print axioms tail
end GuardedWeight
