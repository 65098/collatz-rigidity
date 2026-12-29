import ChargeSeparation
namespace ChargeLanding
open OddCharge CrossScale Clock24 ChargeSeparation

theorem splitOdds (x i j : Nat) :
    odds x (i+j) = odds x i + odds (run x i) j := by
  induction j with
  | zero => simp [odds]
  | succ j ih => rw [← Nat.add_assoc,odds,ih,shifted,odds,Nat.add_assoc]

theorem splitCharge (x i j : Nat) :
    run x i * loss x (i+j) =
    loss x i * top (run x i) j + base x i * loss (run x i) j := by
  have a : run x i * top x (i+j) = top x i * top (run x i) j := by
    unfold top;rw [shifted,Nat.pow_add];ac_rfl
  have b : run x i * base x (i+j) = base x i * base (run x i) j := by
    unfold base;rw [splitOdds,Nat.pow_add];ac_rfl
  unfold loss
  rw [Nat.mul_sub,a,b,Nat.sub_mul,Nat.mul_sub]
  have p := Nat.mul_le_mul_right (top (run x i) j) (ordered x i)
  have q := Nat.mul_le_mul_left (base x i) (ordered (run x i) j)
  omega

theorem inherited (x i j : Nat) :
    loss x i * top (run x i) j ≤ run x i * loss x (i+j) ∧
    top x i * loss (run x i) j ≤ run x i * loss x (i+j) ∧
    run x i * loss x (i+j) ≤
      loss x i * top (run x i) j + top x i * loss (run x i) j := by
  rw [splitCharge]
  have e : top x i=loss x i+base x i := by
    have h := ordered x i
    unfold loss;omega
  refine ⟨Nat.le_add_right _ _,?_,Nat.add_le_add_left (Nat.mul_le_mul_right _ (ordered x i)) _⟩
  rw [e,Nat.add_mul]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) _


def active (x i : Nat) := run x i % 2 = 1

theorem billOdd (x n : Nat) :
    bill (fun i => run x i % 2) n = odds x n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [bill,odds,ih]

theorem early (x i M : Nat) (h : ∀ j < i, active x j → M < run x j) :
    (3*M+4)*loss x i ≤ odds x i * top x i := by
  rw [← billOdd]
  apply upper
  intro j t o
  have d := h j t o
  simp only [o,Nat.one_mul];omega

-- A certified high prefix and a true low visit force a depth cost.
theorem lateFive (x i j r M : Nat)
    (h : ∀ n < i, active x n → M < run x n)
    (hit : run x r = 5) (lt : r < i+j)
    (small : 32 * odds x i < 3*M+4) (posx : 0 < x) :
    top (run x i) j ≤ 16 * loss (run x i) j := by
  have px := pos x i posx
  have a := early x i M h
  have b := Nat.mul_le_mul_right (loss x i) (show 32*odds x i+1 ≤ 3*M+4 by omega)
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc 32] at b
  have c : 32 * loss x i < top x i := by
    by_cases l : loss x i = 0
    · rw [l,Nat.mul_zero];exact px
    · by_cases d : 32 * loss x i < top x i
      · exact d
      have e := Nat.mul_le_mul_left (odds x i) (Nat.le_of_not_gt d)
      rw [Nat.mul_left_comm] at e
      omega
  have k : i ≤ r := by
    by_cases u : r < i
    · have z := forced x r i 5 u hit (by decide)
      omega
    omega
  have o : run (run x i) (r-i) = 5 := by
    rw [← shifted,show i+(r-i)=r by omega,hit]
  have e := forced _ _ j _ (by omega : r-i<j) o (by decide)
  omega
#print axioms splitCharge
#print axioms inherited
#print axioms early
#print axioms lateFive
end ChargeLanding
