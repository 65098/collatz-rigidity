import OptimalShell
namespace TernaryBand
open CrossScale Clock24 HeightGain WordCover FoldShell OddCharge
def Shell (d x : Nat) := 2^d ≤ x ∧ x < 2*2^d
def Band (s z : Nat) := 3^s ≤ z ∧ z < 3^(s+1)

theorem band {d x : Nat} (q : Shell d x) : Band (odds x d) (run x d) := by
  obtain ⟨a,h,g⟩ := RealWindow.offset x d
  have p : 0<2^d := Nat.pow_pos (by decide)
  have u := Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide : 0<2))) g
  have r := Nat.mul_le_mul_left (3^odds x d) q.1
  have t := Nat.mul_lt_mul_of_pos_left q.2 (Nat.pow_pos (by decide : 0<3) : 0<3^odds x d)
  rw [Nat.mul_left_comm] at t
  rw [Nat.mul_comm (2^d)] at h
  constructor
  · apply Nat.le_of_mul_le_mul_right _ p
    omega
  · apply Nat.lt_of_mul_lt_mul_right (a := 2^d)
    rw [Nat.pow_succ,Nat.mul_right_comm]
    omega

theorem unique {s t z : Nat} (a : Band s z) (b : Band t z) : s=t := by
  by_cases p : s<t
  · have := Nat.pow_le_pow_right (by decide : 0<3) (show s+1≤t by omega)
    exact False.elim (Nat.not_lt_of_ge (Nat.le_trans this b.1) a.2)
  by_cases u : t<s
  · have := Nat.pow_le_pow_right (by decide : 0<3) (show t+1≤s by omega)
    exact False.elim (Nat.not_lt_of_ge (Nat.le_trans this a.1) b.2)
  omega

theorem depth {d e x y : Nat} (q : Shell d x) (w : Shell e y)
    (h : run x d=run y e) : odds x d=odds y e :=
  unique (h ▸ band q : Band (odds x d) (run y e)) (band w)

theorem atCut {d e x y : Nat} (q : Shell d x) (w : Shell e y)
    (h : run x d=run y e) : EqWord (d+e) (2^e*x) (2^d*y) := by
  have a := ClockLift.delay e x
  have b := ClockLift.delay d y
  constructor
  · conv => lhs; rw [Nat.add_comm,shifted,a.1]
    rw [shifted,b.1,h]
  · conv => lhs; rw [Nat.add_comm,ChargeLanding.splitOdds,a.1,a.2]
    rw [ChargeLanding.splitOdds,b.1,b.2,depth q w h]

-- If the endpoint leaves the expected half-open trinary interval,
-- the original source is within a narrow strip of the right edge.
theorem strip {d x : Nat} (q : 2*3^odds x d ≤ run x d) :
    2^odds x d*(2*2^d-x) < 2^d := by
  obtain ⟨a,h,g⟩ := RealWindow.offset x d
  have p : 0<2^d := Nat.pow_pos (by decide)
  have t := Nat.mul_le_mul_left (2^d) q
  rw [h,show 2^d*(2*3^odds x d)=3^odds x d*(2*2^d) by ac_rfl] at t
  have k : 3^odds x d*(2*2^d-x)≤a := by rw [Nat.mul_sub];omega
  have u := Nat.mul_le_mul_left (2^odds x d) k
  rw [Nat.mul_left_comm] at u
  rw [Nat.mul_add] at g
  have := Nat.mul_pos (Nat.pow_pos (by decide : 0<2) : 0<2^odds x d) p
  exact Nat.lt_of_mul_lt_mul_left (by omega : 3^odds x d*(2^odds x d*(2*2^d-x)) < 3^odds x d*2^d)

theorem window (x d A B L : Nat) (_pos : 0<L)
    (l : A*2^d ≤ L*x) (r : L*x < B*2^d) :
    A*3^odds x d ≤ L*run x d ∧
    2^odds x d*(L*run x d-B*3^odds x d) ≤ L*3^odds x d := by
  obtain ⟨a,h,g⟩ := RealWindow.offset x d
  have p : 0<2^d := Nat.pow_pos (by decide)
  have v := Nat.mul_le_mul_left (3^odds x d) l
  have w := Nat.mul_le_mul_left (3^odds x d) (Nat.le_of_lt r)
  rw [← Nat.mul_assoc,Nat.mul_comm _ A,Nat.mul_left_comm] at v
  rw [← Nat.mul_assoc _ B,Nat.mul_comm _ B,Nat.mul_left_comm] at w
  have f := congrArg (fun t => L*t) h
  simp only [Nat.mul_add] at f
  rw [Nat.mul_left_comm L (2^d),Nat.mul_comm (2^d)] at f
  constructor
  · apply Nat.le_of_mul_le_mul_right _ p
    omega
  · have j : (L*run x d-B*3^odds x d)*2^d ≤ L*a := by rw [Nat.sub_mul];omega
    have u := Nat.mul_le_mul_left (2^odds x d) j
    rw [← Nat.mul_assoc,Nat.mul_left_comm _ L] at u
    have v := Nat.mul_le_mul_left L g
    rw [Nat.mul_add, Nat.mul_add,← Nat.mul_assoc L (3^odds x d)] at v
    apply Nat.le_of_mul_le_mul_right _ p
    omega
#print axioms depth
#print axioms atCut
#print axioms strip
#print axioms window
end TernaryBand
