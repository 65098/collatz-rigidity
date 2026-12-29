-- Lean 4.30.0-rc2. Triple simultaneous avoidance.
import GuardRunDeep
import OrbitBirthSeries
namespace GuardRunIsland
open GateTest OrbitPower OrbitBirth GuardRunPack PrimitiveRoots LeakSeries WordCover


def free (M : ℕ → ℕ) (Z : ℕ → ℕ → ℕ) (h t : ℕ) :=
  Avoid (Nat.sqrt ((h+1)/128)) (M h) (Z h) t

theorem lost (M : ℕ → ℕ) (Z : ℕ → ℕ → ℕ) (h : ℕ) (room : M h≤2^(h/4)) :
    tally (fun t => ¬free M Z h t) (2*2^(h+1)) ≤ 2^((h+1)/2) := by
  let r := Nat.sqrt ((h+1)/128)
  let P := fun t => ¬free M Z h t
  have a : r*r≤(h+1)/128 := Nat.sqrt_le _
  have f : (h+1)/128<(r+1)*(r+1) := Nat.lt_succ_sqrt _
  have zero (n : ℕ) : tally (fun t => P t ∧ Avoid r (M h) (Z h) t) n=0 := by
    unfold tally
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [OddCharge.bill,ih]
      simp [P,free,r,bit]
  have room' := room.trans (Nat.pow_le_pow_right (by decide) (by omega : h/4≤(h+1)/4))
  suffices tally P (2*2^(h+1)) ≤ 2^((h+1)/2)+
      tally (fun t => P t ∧ Avoid r (M h) (Z h) t) (2*2^(h+1)) by
    rwa [zero,Nat.add_zero] at this
  by_cases e : r=0
  · rw [e]
    apply Nat.le_trans (GuardRunLoss.charge _ 0 0 (h+1) (M h) 0 (Z h) (by simp [bits,GuardRunBoundary.limit]))
    simp only [pow_zero,one_mul]
    exact Nat.add_le_add (room'.trans (Nat.pow_le_pow_right (by decide) (by omega))) (Nat.le_refl _)
  exact GuardRunLoss.half _ _ (by omega) (by omega) (by omega) room'

theorem pull (M : ℕ → ℕ) (Z : ℕ → ℕ → ℕ) (h : ℕ) (room : M h≤2^(h/4))
    (g : ℕ → ℕ) (v : ∀ t, 0<t → t<2*2^h → g t<2*2^(h+1))
    (inj : ∀ x y, 0<x → 0<y → g x=g y → x=y)
    (P : ℕ → Prop) (pos : ∀ t, P t → 0<t) :
    tally P (2*2^h) ≤ 2^((h+1)/2)+tally (fun t => P t ∧ free M Z h (g t)) (2*2^h) := by
  classical
  have b := sumCover (fun t => P t ∧ ¬free M Z h (g t)) (fun t => ¬free M Z h t)
    (fun j t => 0<t ∧ g t=j) (2*2^h) (2*2^(h+1)) 1
    (fun t l p => ⟨_,v t (pos t p.1) l,p.2,pos t p.1,rfl⟩)
    (by
      intro j _ _
      apply FloorUnion.cover _ (fun _ t => 0<t ∧ g t=j)
      · exact fun _ _ w => ⟨0,by decide,w⟩
      · exact fun _ _ x _ y _ u w => inj x y u.1 w.1 (u.2.trans w.2.symm))
  rw [one_mul] at b
  apply Nat.le_trans (GuardRunPack.split P (fun t => P t ∧ ¬free M Z h (g t)) _)
  apply Nat.add_le_add (b.trans (lost M Z h room))
  unfold tally
  apply HubVariance.mono
  intro t _
  by_cases p : P t <;> simp [bit,p]

noncomputable def triple (M : ℕ → ℕ) (Z : ℕ → ℕ → ℕ) (h : ℕ) :=
  tally (fun t => (((2^h≤t ∧ Island t) ∧ free M Z h (2*t-1)) ∧
    free M Z h (2*t)) ∧ free M Z h (2*t+1)) (2*2^h)

theorem balance (M : ℕ → ℕ) (Z : ℕ → ℕ → ℕ) (h : ℕ) (room : M h≤2^(h/4)) :
    islands (2^h) ≤ 6*2^(h/2)+triple M Z h := by
  let P := fun t => 2^h≤t ∧ Island t
  have u := Nat.two_pow_pos h
  have a := pull M Z h room (fun t => 2*t-1) (by rw [pow_succ];dsimp only;intros;omega)
    (by dsimp only;intros;omega) P (fun t v => u.trans_le v.1)
  have b := pull M Z h room (fun t => 2*t) (by rw [pow_succ];dsimp only;intros;omega)
    (by dsimp only;intros;omega) (fun t => P t ∧ free M Z h (2*t-1)) (fun t v => u.trans_le v.1.1)
  have c := pull M Z h room (fun t => 2*t+1) (by rw [pow_succ];dsimp only;intros;omega)
    (by dsimp only;intros;omega) (fun t => (P t ∧ free M Z h (2*t-1)) ∧ free M Z h (2*t))
    (fun t v => u.trans_le v.1.1.1)
  have f := Nat.pow_le_pow_right (by decide : 0<2) (by omega : (h+1)/2≤h/2+1)
  rw [pow_succ] at f
  unfold islands triple
  dsimp only [P] at a b c
  omega

theorem deep (bad : ∃ x, 0<x ∧ ¬Converges x) (M : ℕ → ℕ) (Z : ℕ → ℕ → ℕ)
    (room : ∀ h, M h≤2^(h/4)) :
    ¬Summable (fun h : ℕ => (triple M Z h : ℝ)/2^h) := by
  intro s
  apply OrbitBirthSeries.isolated bad
  have g := summable_geometric_of_lt_one (by norm_num : (0:ℝ)≤3/4) (by norm_num)
  apply Summable.of_nonneg_of_le (fun h => by unfold OrbitBirthSeries.rate;positivity) _ ((g.mul_left 6).add s)
  intro h
  have u : (islands (2^h) : ℝ)≤6*2^(h/2)+(triple M Z h : ℝ) := by
    exact_mod_cast balance M Z h (room h)
  apply le_trans (div_le_div_of_nonneg_right u (by positivity))
  rw [add_div,mul_div_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left (GuardRunSeries.geom h) (by norm_num)) le_rfl

#print axioms deep
end GuardRunIsland
