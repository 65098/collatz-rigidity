-- Lean 4.30.0-rc2. The earlier point is ordered by accumulated odd count.
import IslandPortRatioOrder
namespace IslandPortRatioReturn
open CrossScale Clock24 GateTest IslandPortRatioProduct IslandPortRatioReduced
open IslandPortRatioOrder OddCharge ChargeLanding
def tag (X Y L : ℕ) : ℤ := 3^odds Y L * (loss X L:ℤ)
theorem oddTag {X L : ℕ} (Y : ℕ) (p : X%2=1) (v : 0 < L) :
    tag X Y L%2=1 := by
  have m (i : ℕ) : (3:ℤ)^i%2=1 := by
    have := (show (3:ℤ) ≡ 1 [ZMOD 2] by decide).pow i
    rw [one_pow] at this;exact this
  have f : (loss X L:ℤ)+3^odds X L*(X:ℤ)=2^L*(run X L:ℤ) := by
    exact_mod_cast ForkCollision.lossEq X L
  have b : (2:ℤ)∣2^L*(run X L:ℤ) := dvd_mul_of_dvd_left (dvd_pow_self _ v.ne') _
  rw [← f,Int.dvd_iff_emod_eq_zero,Int.add_emod,Int.mul_emod,m,one_mul] at b
  rw [tag,Int.mul_emod,m,one_mul]
  omega

theorem balance (x y t L q : ℕ) (s : odds y t=odds x t+q) :
    (2:ℤ)^L*((U x y (t+L):ℤ)-U y x (t+L)) =
      3^odds y (t+L)*3^odds (run x t) L*(run x t:ℤ)-
      3^odds x (t+L)*3^odds (run y t) L*(run y t:ℤ)+
      3^odds x t*(3^q*tag (run x t) (run y t) L-tag (run y t) (run x t) L) := by
  have e (z : ℕ) :
      (2:ℤ)^L*(run z (t+L):ℤ)=loss (run z t) L+3^odds (run z t) L*(run z t:ℤ) := by
    rw [shifted]
    exact_mod_cast (ForkCollision.lossEq (run z t) L).symm
  unfold U tag
  push_cast
  rw [mul_sub,mul_left_comm (2^L:ℤ),mul_left_comm (2^L:ℤ),e,e,
    splitOdds,splitOdds,s,pow_add,pow_add,pow_add]
  ring

theorem congruent {x y t L q r R : ℕ} (s : odds y t=odds x t+q)
    (p : (2:ℤ)^r ∣ (U x y t:ℤ)-U y x t)
    (u : (2:ℤ)^R ∣ (U x y (t+L):ℤ)-U y x (t+L)) (w : r≤L+R) :
    (2:ℤ)^r ∣ 3^q*tag (run x t) (run y t) L-tag (run y t) (run x t) L := by
  have h : (2:ℤ)^r ∣ 2^L*((U x y (t+L):ℤ)-U y x (t+L)) := by
    apply dvd_trans (pow_dvd_pow 2 w)
    rw [pow_add];exact mul_dvd_mul_left _ u
  rw [balance x y t L q s] at h
  have a : (2:ℤ)^r ∣ 3^odds y (t+L)*3^odds (run x t) L*(run x t:ℤ)-
      3^odds x (t+L)*3^odds (run y t) L*(run y t:ℤ) := by
    convert dvd_mul_of_dvd_right p ((3:ℤ)^odds (run x t) L*3^odds (run y t) L) using 1
    unfold U
    push_cast
    rw [splitOdds,splitOdds,pow_add,pow_add]
    ring
  have o : (3:ℤ)^odds x t%2=1 := by
    have := (show (3:ℤ) ≡ 1 [ZMOD 2] by decide).pow (odds x t)
    rw [one_pow] at this;exact this
  apply cancel o
  rw [mul_comm]
  exact (dvd_add_right a).mp h

theorem unique {A B : ℤ} {k q q' : ℕ} (m : A%2=1)
    (p : (2:ℤ)^(k+2) ∣ 3^q*A-B) (p' : (2:ℤ)^(k+2) ∣ 3^q'*A-B)
    (l : q≤q') : 2^k ∣ q'-q := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [Nat.add_sub_cancel_left]
  apply order
  have o : ((3:ℤ)^q*A)%2=1 := by
    have e := (show (3:ℤ) ≡ 1 [ZMOD 2] by decide).pow q
    rw [one_pow] at e
    rw [Int.mul_emod,m,show (3:ℤ)^q%2=1 from e];decide
  apply cancel o
  convert dvd_sub p' p using 1
  rw [pow_add];ring

def returnAt (k q : ℕ) (A B : ℤ) :=
  ∃ x y t L R : ℕ, 0 < L ∧ run x t%2=1 ∧ odds y t=odds x t+q ∧
    (2:ℤ)^(k+2) ∣ (U x y t:ℤ)-U y x t ∧
    (2:ℤ)^R ∣ (U x y (t+L):ℤ)-U y x (t+L) ∧ k+2≤L+R ∧
    tag (run x t) (run y t) L=A ∧ tag (run y t) (run x t) L=B

theorem restrict {k q : ℕ} {A B : ℤ} (p : returnAt k q A B) :
    A%2=1 ∧ (2:ℤ)^(k+2) ∣ 3^q*A-B := by
  obtain ⟨x,y,t,L,R,v,a,s,p,u,w,rfl,rfl⟩ := p
  exact ⟨oddTag _ a v,congruent s p u w⟩
theorem rigid {k q q' : ℕ} {A B : ℤ}
    (p : returnAt k q A B) (p' : returnAt k q' A B)
    (f : q<2^k) (g : q'<2^k) : q=q' := by
  obtain ⟨m,u⟩ := restrict p
  have v := (restrict p').2
  rcases lt_trichotomy q q' with h|h|h
  · have := Nat.le_of_dvd (by omega) (unique m u v h.le);omega
  · exact h
  have := Nat.le_of_dvd (by omega) (unique m v u h.le);omega
#print axioms rigid
#print axioms restrict
end IslandPortRatioReturn
