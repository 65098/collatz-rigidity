import FloorDefect
import FloorBitsPrefix

/-! The two columns above each binary prefix become consecutive points
of one odd-step arithmetic progression after r shortcut steps. -/
namespace FloorBitsShadow
open CrossScale Clock24 Q3ShellCount Finset FloorRoot FloorBitsPrefix
noncomputable section
variable {M p r h t x : ℕ} {f : ℕ → ℝ}

def high (M : ℕ) (f : ℕ → ℝ) : Prop := ∀ x ≥ M, f x = f (T x)

def target (p r s : ℕ) := run p r + 3^(odds p r)*s

theorem travel (v : high M f) (d : M*2^r ≤ x) : f x = f (run x r) := by
  induction r generalizing x with
  | zero => rfl
  | succ r ih =>
    rw [Nat.add_comm,shifted]
    change f x = f (run (T x) r)
    rw [pow_succ,←mul_assoc] at d
    have u : M ≤ M*2^r := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
    exact (v _ (by omega)).trans (ih (x:=T x) (by unfold T;split <;> omega))

theorem shadow (v : high M f) {s : ℕ} (d : M ≤ s) :
    f (p+2^r*s) = f (target p r s) := by
  have a : M*2^r ≤ p+2^r*s :=
    (Nat.mul_comm ..).le.trans ((Nat.mul_le_mul_left (2^r) d).trans (Nat.le_add_left ..))
  rw [travel v a,(DeepFork.shadow ..).2,target]

def branch (f : ℕ → ℝ) (h r p a : ℕ) :=
  (∑ t ∈ Ico (2^(h-r-1)) (2^(h-r)), f (target p r (2*t+a))) / (2:ℝ)^(h-r-1)

def energy (f : ℕ → ℝ) (h r : ℕ) :=
  (∑ p ∈ range (2^r), (branch f h r p 0 - branch f h r p 1)^2)/(4*(2:ℝ)^r)

theorem child (v : high M f) (l : r<h) (u : M≤2^(h-r)) (m : p<2^r)
    {a : ℕ} (e : a≤1) : avg f h (r+1) (p+2^r*a) = branch f h r p a := by
  have y : p+2^r*a < 2^(r+1) := by
    rw [pow_succ]
    have := Nat.mul_le_mul_left (2^r) e
    omega
  have t : 2*2^(h-r-1) = 2^(h-r) := by
    rw [←pow_succ',Nat.sub_add_cancel (by omega : 1≤h-r)]
  rw [FloorBitsPrefix.prefix f l y,branch,show h-r.succ=h-r-1 by omega,t]
  congr 1
  apply sum_congr rfl
  intro j hj
  have q := (mem_Ico.mp hj).1
  rw [show p+2^r*a+2^(r+1)*j=p+2^r*(2*j+a) by rw [pow_succ];ring]
  exact shadow v (by omega)

theorem transport (v : high M f) (l : r<h) (u : M≤2^(h-r)) :
    B f h r = energy f h r := by
  unfold B energy
  congr 1
  apply sum_congr rfl
  intro p hp
  have e := child v l u (mem_range.mp hp) (by decide : 0≤1)
  have o := child v l u (mem_range.mp hp) (le_refl 1)
  simp only [mul_zero,add_zero,mul_one] at e o
  rw [e,o]

theorem full (v : ∀ x, 0<x → f x = f (T x)) (l : r<h) : B f h r = energy f h r :=
  transport (M:=1) v l (Nat.two_pow_pos _)

theorem early (v : high 32 f) (l : r+5≤h) : B f h r = energy f h r :=
  transport v (by omega) (Nat.pow_le_pow_right (by decide : 0<2) (by omega : 5≤h-r))

def indicator (P : ℕ → Prop) [DecidablePred P] (x : ℕ) : ℝ :=
  if P x then 1 else 0

theorem bit {P : ℕ → Prop} [DecidablePred P] (h r : ℕ) :
    FloorBits.B ((box h).filter P) h r = B (indicator P) h r := by
  rw [←B_bit (filter_subset P (box h))]
  have q (u : ℕ) : avg (FloorBitsPrefix.bit ((box h).filter P)) h (r+1) u =
      avg (indicator P) h (r+1) u := by
    unfold avg
    congr 1
    apply sum_congr rfl
    intro x hx
    simp [FloorBitsPrefix.bit,indicator,(mem_filter.mp hx).1]
  simp only [B,q]

theorem color {P : ℕ → Prop} [DecidablePred P] (v : ∀ x ≥ M, P x ↔ P (T x))
    (l : r<h) (u : M≤2^(h-r)) :
    FloorBits.B ((box h).filter P) h r = energy (indicator P) h r := by
  rw [bit]
  apply transport (M:=M) _ l u
  intro x d
  simp [indicator,v x d]

open Classical in
theorem five (l : r+5≤h) :
    FloorBits.B (FloorDefect.color h) h r = energy (indicator (Hits 5)) h r := by
  apply color (M:=32) (P:=Hits 5) _ (by omega)
    (Nat.pow_le_pow_right (by decide : 0<2) (by omega : 5≤h-r))
  exact fun x hx => (FloorDefect.defect x).mpr (by omega)

def alternating (f : ℕ → ℝ) (h r p : ℕ) :=
  ∑ t ∈ Ico (2^(h-r-1)) (2^(h-r)),
    (f (target p r (2*t)) - f (target p r (2*t+1)))

theorem square (f : ℕ → ℝ) (h r : ℕ) :
    energy f h r =
      (∑ p ∈ range (2^r), (alternating f h r p)^2) /
        (4*(2:ℝ)^r*(2^(h-r-1))^2) := by
  have q (p : ℕ) : branch f h r p 0 - branch f h r p 1 =
      alternating f h r p / 2^(h-r-1) := by
    simp only [branch,alternating,add_zero,sum_sub_distrib,sub_div]
  unfold energy
  simp_rw [q,div_pow]
  rw [←sum_div,div_div,mul_comm (((2:ℝ)^(h-r-1))^2)]

open Classical in
theorem bad (l : r<h) :
    FloorBits.B (FloorForce.bad h) h r =
      energy (indicator (fun x => ¬GateTest.Converges x)) h r := by
  apply color (M:=1) (P:=fun x => ¬GateTest.Converges x) _ l (Nat.two_pow_pos _)
  exact fun x _ => not_congr (WordCover.reach x 1)

#print axioms square
#print axioms bad
#print axioms shadow
#print axioms child
#print axioms full
#print axioms early
#print axioms five
end
end FloorBitsShadow
