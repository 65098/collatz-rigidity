-- Lean 4.30.0-rc2. Separation for every rational displacement on the same core matching.
import GuardDualHalf
namespace GuardDualShift
open GuardDualTable GuardDualSync GuardDualStrip GuardDualOrder GuardDualSlope GuardDualHalf
open ForestGateFamily ForestDualGate GateTest ForestCoreMatrix Finset Classical Filter
noncomputable section
variable {n : ℕ} {S : Finset ℕ} {D : ℕ → Data n}
def Ordered (S : Finset ℕ) (D : ℕ → Data n) := Grid S D ∧ (∀ i∈S, Deep (D i)) ∧
    ∀ i∈S,∀ k∈S,low (D i)<low (D k) → Shrink (D i) (D k)
def shift (j k : Fin (n+1)) (a b : ℕ) (F : Data n) : ℤ :=
  (b:ℤ)*F.v k-(a:ℤ)*F.z j
theorem gap {F G : Data n} (s : Shrink F G) {j k : Fin (n+1)} {a b d : ℕ}
    (l : G.h k+d≤G.h j) (h : 48*a≤b*2^d) :
    ((b*2^d:ℕ):ℤ)≤24*(shift j k a b G-shift j k a b F) := by
  have u := (s j k false true).1
  have v := (s k j true false).1
  have p := across s j k false true (by omega)
  have w := (Nat.mul_le_mul_right (sep F G j false)
    (Nat.pow_le_pow_right (by decide : 0<2) (by omega : d≤G.h j-G.h k))).trans p
  have e : b*2^d+24*a*sep F G j false ≤ 24*b*sep F G k true := by
    linarith only [Nat.mul_le_mul_left b w,Nat.mul_le_mul_right (sep F G j false) h,
      Nat.mul_le_mul_left (b*2^d) u]
  simp only [sep,out,Bool.false_eq_true,↓reduceIte] at u v e
  have y : F.z j≤G.z j := by omega
  have z : F.v k≤G.v k := by omega
  zify [y,z] at e
  unfold shift
  push_cast
  linarith only [e]
theorem spacing (t : Ordered S D) {r : ℕ} (w : r∈S) {j k : Fin (n+1)} {a b d : ℕ}
    (l : (D r).h k+d≤(D r).h j) (h : 48*a≤b*2^d)
    {i m : ℕ} (u : i∈S) (v : m∈S) (e : low (D i)<low (D m)) :
    ((b*2^d:ℕ):ℤ)≤24*(shift j k a b (D m)-shift j k a b (D i)) := by
  rw [(t.1.1.2.1 _ w _ v k).1,(t.1.1.2.1 _ w _ v j).1] at l
  exact gap (t.2.2 i u m v e) l h
theorem interval (t : Ordered S D) {r : ℕ} (w : r∈S) {j k : Fin (n+1)} {a b d : ℕ}
    (l : (D r).h k+d≤(D r).h j) (h : 48*a≤b*2^d) (p : 0<b)
    (c : ℤ) (W : ℕ) :
    let U := S.filter fun i => shift j k a b (D i)∈Icc c (c+W)
    U.card ≤ 24*W/(b*2^d)+1 := by
  let f := fun i => shift j k a b (D i)
  let B := b*2^d
  let key := fun i => (24*(f i-c).toNat)/B
  have pos : 0<B := by unfold B;positivity
  let U := S.filter fun i => f i∈Icc c (c+W)
  have mem (i) (v : i∈U) := mem_Icc.mp (mem_filter.mp v).2
  have step {i m} (u : i∈U) (v : m∈U) (e : low (D i)<low (D m)) : key i<key m := by
    have g : (B:ℤ)≤24*(f m-f i) :=
      spacing t w l h (mem_filter.mp u).1 (mem_filter.mp v).1 e
    have := mem i u
    have := mem m v
    apply Nat.le_div_iff_mul_le pos |>.mpr
    change (24*(f i-c).toNat/B+1)*B≤_
    rw [add_mul,one_mul]
    have := Nat.div_mul_le_self (24*(f i-c).toNat) B
    omega
  change U.card≤_
  rw [← card_range (24*W/(b*2^d)+1)]
  apply card_le_card_of_injOn key
  · intro i u
    have := mem i u
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.mul_le_mul_left _
      (show (f i-c).toNat≤W by omega))))
  intro i u m v e
  rcases lt_trichotomy (low (D i)) (low (D m)) with q|q|q
  · exact ((step u v q).ne e).elim
  · exact distinct t.1 (mem_filter.mp u).1 (mem_filter.mp v).1 q
  exact ((step v u q).ne e.symm).elim

theorem colors (t : Ordered S D) {i m : ℕ} (u : i∈S) (v : m∈S)
    (j k : Fin (n+1)) : Converges ((D i).z j) ∧ ¬Converges ((D m).v k) :=
  ⟨((t.1.1.1 i u).2 j).2.2.2.2.2.2.1,((t.1.1.1 m v).2 k).2.2.2.2.2.2.2⟩
#print axioms interval
#print axioms colors
end
end GuardDualShift
