-- Lean 4.30-rc2. The centre has a forced delay even in the arithmetic control.
import GuardArmNine
import IslandNinePower
namespace GuardArmDelay
open GuardRunBoundary GuardRunPrefix GuardRunStack GuardArmFilter CrossScale Clock24
open IslandNineMass IslandNinePower ChargeLanding AdjacentSmall

theorem normal (x n : ℕ) :
    ∃ j v i, x=2^j*v ∧ n=j+i ∧ Path (odds x n) v (run x n) i := by
  induction n generalizing x with
  | zero => exact ⟨0,x,0,by simp,rfl,.stop x⟩
  | succ n ih =>
    obtain ⟨j,v,i,b,e,p⟩ := ih (T x)
    have u : odds x (n+1)=x%2+odds (T x) n ∧ run x (n+1)=run (T x) n := by
      rw [Nat.add_comm n 1,splitOdds,shifted];simp [odds,run]
    rw [u.1,u.2]
    by_cases f : x%2=0
    · rw [f,zero_add]
      refine ⟨j+1,v,i,?_,by omega,p⟩
      rw [pow_succ',mul_assoc,← b,T,if_pos f];omega
    rw [show x%2=1 by omega,Nat.add_comm 1 (odds (T x) n)]
    have g : 2^j*v+1=3^1*(x/2+1) := by
      rw [← b,T,if_neg f,pow_one];omega
    have a := Path.step g p
    rw [show 2^1*(x/2+1)-1=x by omega] at a
    exact ⟨0,x,1+j+i,by simp,by omega,a⟩

theorem denseOdds {h d t : ℕ} (g : Dense h d t) :
    cut h < (h+1)/2+4*(odds (2*t+d) (h+1)+1) := by
  obtain ⟨j,v,i,e,b,p⟩ := normal (2*t+d) (h+1)
  have f : 2^j*v+1=3^0*(2*t+d+1) := by rw [← e];simp
  have a := Path.step f p
  rw [pow_zero,one_mul,Nat.add_sub_cancel,zero_add,← b] at a
  exact g _ _ _ (Nat.le_refl _) a

def Base (a b h t : ℕ) := P h t ∧ IslandGap.Wide (W a b h) h t

theorem control {a b : ℕ} (v : 9*b<a)
    (M : ℕ → ℕ) (Z : ℕ → ℕ → ℕ) (room : ∀ h, M h≤2^(h/4)) :
    ¬Summable (rate (Full (Base a b) M Z)) :=
  GuardArmFilter.transfer _ (fun _ _ p => p.1.1) (IslandNinePower.deep v) M Z room

theorem height {a b M Z h t} (p : Full (Base a b) M Z h t) :
    cut h < (h+1)/2+4*(odds (2*t) (h+1)+1) ∧
    3^(odds (2*t) (h+1)+W a b h+1)≤run (2*t+1) (h+1) := by
  have q : Base a b h t := p.1.1.1.1.1.1.1.1
  have g := denseOdds p.1.1.1.2
  rw [Nat.add_zero] at g
  refine ⟨g,?_⟩
  have v := IslandNineBand.positive q.1
  have w := q.2.1
  unfold gap at w
  have f : odds (2*t) (h+1)+W a b h+1≤odds (2*t+1) (h+1) := by omega
  have l := q.1.1
  have s := Nat.mul_le_mul
    (show 2^(h+1)≤2*t+1 by rw [pow_succ];omega)
    (Nat.pow_le_pow_right (by decide : 0<3) f)
  rw [Nat.mul_comm (2*t+1)] at s
  exact Nat.le_of_mul_le_mul_left (s.trans (OddCharge.ordered _ _)) (Nat.two_pow_pos _)

theorem clock {a b M Z h t i} (p : Full (Base a b) M Z h t)
    (e : run (2*t+1) i=1) :
    2*(h+1)+3*(odds (2*t) (h+1)+W a b h+1)≤2*i := by
  have l := (show Base a b h t from p.1.1.1.1.1.1.1.1).1.1
  have v := AdjacentBand.lower (2*t+1) i
  rw [e,mul_one] at v
  have m : h+1≤ i := by
    by_contra! u
    have := Nat.pow_le_pow_right (by decide : 0<2) (by omega : i≤h)
    omega
  have x := AdjacentBand.lower (run (2*t+1) (h+1)) (i-(h+1))
  rw [← shifted,Nat.add_sub_of_le m,e,mul_one] at x
  let n := odds (2*t) (h+1)+W a b h+1
  have y : 2^(3*n)≤2^((i-(h+1))*2) := by
    rw [Nat.pow_mul,Nat.pow_mul]
    apply le_trans (Nat.pow_le_pow_left (by decide : 2^3≤3^2) n)
    rw [← Nat.pow_mul,Nat.mul_comm 2 n,Nat.pow_mul]
    exact Nat.pow_le_pow_left ((height p).2.trans x) 2
  have := Nat.le_of_not_gt (fun g => Nat.not_lt_of_ge y (pow_lt_pow_right₀ (by decide) g))
  unfold n at *;omega

#print axioms control
#print axioms clock
end GuardArmDelay
