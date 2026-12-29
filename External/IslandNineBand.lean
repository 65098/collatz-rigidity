-- Lean 4.30.0-rc2 external. Arithmetic candidates only, no convergence labels.
import IslandNineMass
import IslandFixed

namespace IslandNineBand
open IslandNineMass IslandNine GuardArmWalk GuardArmRange GuardRunStack Clock24 CrossScale
open PrimitiveRoots Classical WordCover AdjacentSmall IslandEscape Filter

theorem positive {h t : ℕ} (p : P h t) :
    odds (2*t) (h+1)<odds (2*t+1) (h+1) := by
  have v := p.2.2
  unfold score D od at v
  simp only [zero_mul,add_zero] at v
  exact_mod_cast (show (odds (2*t) (h+1) : ℝ)<odds (2*t+1) (h+1) by linarith)

theorem charge {h t K : ℕ} (_l : t<2*2^h) (p : P h t)
    (b : gap (2*t) (h+1)≤K) : active K (h+1) (2*(t-2^h)) := by
  have w := p.1
  have a := (DeepFork.shadow (2*(t-2^h)) 1 (h+1)).1
  have c := (DeepFork.shadow (2*(t-2^h)+1) 1 (h+1)).1
  rw [mul_one,pow_succ',show 2*(t-2^h)+2*2^h=2*t by omega] at a
  rw [mul_one,pow_succ',show 2*(t-2^h)+1+2*2^h=2*t+1 by omega] at c
  have := positive p
  unfold active SummitResidue.Bad gap
  unfold gap at b
  constructor
  · rintro ⟨_,e⟩;omega
  omega

theorem cut (R : ℕ → ℕ) (s : Summable (activeRate R)) :
    ¬Summable (rate (fun h t => P h t ∧ R h<gap (2*t) (h+1))) := by
  intro b
  apply diverge
  apply Summable.of_nonneg_of_le (fun h => by unfold rate;positivity) _ (b.add (s.mul_left 2))
  intro h
  have m : tally (fun t => P h t ∧ gap (2*t) (h+1)≤R h) (2*2^h) ≤
      tally (active (R h) (h+1)) (2^(h+1)) := by
    rw [← one_mul (tally (active _ _) _)]
    apply sumCover _ _ (fun i t => 2^h≤t ∧ i=2*(t-2^h))
    · intro t l v
      exact ⟨_,by rw [pow_succ'];show 2*(t-2^h)<_;omega,charge l v.1 v.2,v.1.1,rfl⟩
    intro i _ _
    apply FloorUnion.cover _ (fun _ t => 2^h≤t ∧ i=2*(t-2^h))
    · exact fun t _ v => ⟨0,by decide,v⟩
    intro _ _ _ _ _ _ a b
    omega
  have u := GuardRunPack.split (P h) (fun t => P h t ∧ R h<gap (2*t) (h+1)) (2*2^h)
  have j : tally (P h) (2*2^h) ≤
      tally (fun t => P h t ∧ R h<gap (2*t) (h+1)) (2*2^h) +
      tally (active (R h) (h+1)) (2^(h+1)) := by
    apply le_trans u
    apply Nat.add_le_add_left
    apply le_trans _ m
    unfold tally
    apply HubVariance.mono
    intro i _
    by_cases g : P h i <;> simp [bit,g]
  unfold rate activeRate
  rw [pow_succ' (2:ℝ),← mul_div_assoc,mul_div_mul_left _ _ (by norm_num : (2:ℝ)≠0),← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast j

def Q (R : ℕ → ℕ) (h t : ℕ) :=
  2^h≤t ∧ t%256=29 ∧ run (2*t) 9=run (2*t+2) 9 ∧
    odds (2*t) 9=odds (2*t+2) 9 ∧ IslandGap.Wide (R h) h t ∧ Moderate h t

theorem valid {h t : ℕ} (l : 8≤h) (p : P h t) (R : ℕ → ℕ)
    (b : R h < gap (2*t) (h+1)) (m : Moderate h t) : Q R h t := by
  have u := p.2.1
  have k : x (t/256)=t := by unfold x;omega
  have w := row (t/256)
  rw [k] at w
  have e := w.1.1.trans w.2.2.1.symm
  have o := w.1.2.trans w.2.2.2.symm
  have j : odds (2*t) (h+1)=odds (2*t+2) (h+1) := by
    rw [show h+1=9+(h-8) by omega,ChargeLanding.splitOdds,ChargeLanding.splitOdds (2*t+2),e,o]
  refine ⟨p.1,u,e,o,⟨b,?_⟩,m⟩
  unfold gap at b ⊢
  rw [show 2*t+1+1=2*t+2 by omega,← j,add_comm]
  exact b

theorem deep (R : ℕ → ℕ) (s : Summable (activeRate R)) : ¬Summable (rate (Q R)) := by
  intro g
  apply GuardArmRange.band _ (cut R s)
  apply (summable_nat_add_iff 8).mp
  apply Summable.of_nonneg_of_le (fun i => by unfold rate;positivity) _ ((summable_nat_add_iff 8).mpr g)
  intro i
  unfold rate
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  unfold tally
  apply HubVariance.mono
  intro t _
  by_cases p : (P (i+8) t ∧ R (i+8)<gap (2*t) (i+8+1)) ∧ Moderate (i+8) t
  · have z := valid (by omega : 8 ≤ i+8) p.1.1 R p.1.2 p.2
    simp [bit,p,z]
  simp only [bit,if_neg p]
  exact Nat.zero_le _

theorem existsRate :
    ∃ R : ℕ → ℕ, Tendsto R atTop atTop ∧ Summable (activeRate R) ∧ ¬Summable (rate (Q R)) := by
  obtain ⟨R,t,s⟩ := IslandDiagonal.diagonal IslandFixed.small
  exact ⟨R,t,s,deep R s⟩
#print axioms deep
#print axioms existsRate
end IslandNineBand
