-- Lean 4.30-rc2. Disjoint time windows for short pairs and low ancestors.
import GuardClockWall
import GuardArmStrip
namespace GuardClockExit
open GuardClockWall GuardClockTail GuardClockSlope InverseExit ExitRecord
open CrossScale Clock24 ChargeLanding GateTest GuardArmLayers GuardArmStrip

theorem low {x h i L : ℕ} (l : 2^h≤x) (g : Good h x) (u : run x i≤L)
    (b : L≤2^(h/2)) :
    h≤ i ∧ h≤2*odds x i+h/128 ∧ 5*h≤4*i+3*(h/128) := by
  have a : 2*h+3*odds x i≤2*(i+h/2) := by
    have v := (Nat.mul_le_mul_left _ l).trans ((OddCharge.ordered x i).trans
      (Nat.mul_le_mul_left _ (u.trans b)))
    have w := Nat.pow_le_pow_left v 2
    rw [mul_pow,← pow_mul 3,mul_comm (odds x i),pow_mul 3,← pow_mul 2 h,
      ← pow_add,← pow_mul 2] at w
    have z := Nat.mul_le_mul_right (2^(h*2))
      (Nat.pow_le_pow_left (by decide : 2^3≤3^2) (odds x i))
    rw [← pow_mul,← pow_add] at z
    have := Nat.le_of_not_gt (fun c => Nat.not_lt_of_ge (z.trans w)
      (pow_lt_pow_right₀ (by decide) c))
    omega
  have p (n : ℕ) (e : n≤h) : n≤2*odds x n+h/128 :=
    Nat.le_of_not_gt fun v => g ⟨n,e,.inr v⟩
  have m : h≤ i := by
    by_contra! e
    have := p i e.le
    omega
  have v := splitOdds x h (i-h)
  rw [Nat.add_sub_of_le m] at v
  have := p h le_rfl
  omega

theorem bill {x h L A K a : ℕ} (l : 2^h≤x) (g : Good h x) (v : L≤2^(h/2))
    (f : Bill L A K x a) :
    h≤2*K+h/128 ∧ ∃ i, run x i=a ∧ odds x i=K ∧ 5*h≤4*i+3*(h/128) := by
  obtain ⟨b,i,t,q,r,u⟩ := f
  have z := low l g (L:=L) (i:=i) (by rw [q.1];exact q.2.1) v
  exact ⟨by omega,i+t,by rw [shifted,q.1,r.1],by rw [splitOdds,q.1,u],by omega⟩

theorem keptAt {x h R A : ℕ} {L : ℕ → ℕ} (l : 2^h≤x) (g : Good h x)
    (v : L A≤2^(h/2)) (f : kept L R A x) :
    h≤2*A+h/128 ∧ ∃ i a, run x i=a ∧ odds x i=A ∧ 5*h≤4*i+3*(h/128) := by
  obtain ⟨_,_,_,a,_,q,_⟩ := f
  obtain ⟨c,i,w⟩ := bill l g v q
  exact ⟨c,i,a,w⟩

theorem eitherArm {x h R A B : ℕ} {L : ℕ → ℕ} (m : Monotone L) (z : 0<h)
    (l : 2^h≤x) (g : Both h x) (v : L A≤2^(h/2)) (f : kept L R A x)
    (p : kept L R B x) :
    A=B ∧ h≤2*A+h/128 ∧
    (∀ i≤h+h/128, 2^(h/2)<run (x+1) i) := by
  refine ⟨ExitRecord.once m f p,(keptAt l g.1 v f).1,?_⟩
  intro i a
  by_contra! b
  have u := low (l.trans (Nat.le_succ _)) g.2 b le_rfl
  omega

theorem stripTime {x h T L : ℕ} (a : 128≤h) (l : 2^h≤x) (g : Both h x)
    (f : Strip T L x) :
    7*h≤4*T+3*(h/128)+4 ∧ h+h/128<T := by
  have p : Test T x := f ⟨0,by omega⟩
  have u := p.1
  have m := low l g.1 u (Nat.pow_le_pow_right (by decide : 0<2) (by omega : 1≤h/2))
  have b := (Nat.mul_le_mul_left _ l).trans ((OddCharge.ordered x T).trans (Nat.mul_le_mul_left _ u))
  have w := Nat.pow_le_pow_left b 2
  rw [mul_pow,← pow_mul 3,mul_comm (odds x T),pow_mul 3,← pow_mul 2 h,
      ← pow_succ,← pow_mul 2] at w
  have z := Nat.mul_le_mul_right (2^(h*2))
    (Nat.pow_le_pow_left (by decide : 2^3≤3^2) (odds x T))
  rw [← pow_mul,← pow_add] at z
  have := Nat.le_of_not_gt (fun c => Nat.not_lt_of_ge (z.trans w)
    (pow_lt_pow_right₀ (by decide) c))
  omega

#print axioms bill
#print axioms stripTime
end GuardClockExit
