-- Optional interface to the joint three-arm modules, Lean 4.30.0-rc2.
import ActiveClock
import ActiveJoin
namespace ActiveAfter
open IslandPower GateTest ActiveClock GuardRunStack CrossScale AdjacentSmall
open Clock24 SummitResidue PrimitiveRoots WordCover FloorUnion Classical

def cheap (R : ℕ → ℕ) (h t : ℕ) := 2^h≤t ∧
  (caught (R h) (h+1) (2*t) ∨ caught (R h) (h+1) (2*t+1))

theorem tallyBound (R : ℕ → ℕ) (h : ℕ) :
    tally (cheap R h) (2*2^h) ≤ tally (active (R h) (h+1)) (2^(h+1)) := by
  rw [← Nat.one_mul (tally (active (R h) (h+1)) _)]
  apply sumCover _ _ (fun j t => 2*t≤j+2^(h+1) ∧ j+2^(h+1)≤2*t+1)
  · intro t u p
    obtain ⟨a,w⟩ := p
    have k : 2^(h+1)=2*2^h := pow_succ' _ _
    have aux (x : ℕ) (l : 2*t≤x) (v : x≤2*t+1) (c : caught (R h) (h+1) x) :
        ∃ j<2^(h+1), active (R h) (h+1) j ∧ 2*t≤j+2^(h+1) ∧ j+2^(h+1)≤2*t+1 := by
      have z := bound (by omega : 2^(h+1)≤x) c
      have m : x%2^(h+1)=x-2^(h+1) := by
        conv => lhs;arg 1;rw [← Nat.add_sub_of_le (by omega : 2^(h+1)≤x)]
        rw [Nat.add_mod_left,Nat.mod_eq_of_lt (by omega)]
      rw [m] at z
      exact ⟨_,by omega,z,by omega,by omega⟩
    rcases w with y|y
    · exact aux _ le_rfl (by omega) y
    · exact aux _ (by omega) le_rfl y
  · intro j _ _
    apply cover _ (fun _ i => 2*i≤j+2^(h+1) ∧ j+2^(h+1)≤2*i+1)
    · exact fun _ _ p => ⟨0,by decide,p⟩
    · intro _ _ _ _ _ _ a b;omega

theorem paid {a b : ℕ} (l : 4*b<a) :
    Summable (rate (cheap (threshold a b))) := by
  apply Summable.of_nonneg_of_le (fun h => by unfold rate;positivity) _ ((ActiveJoin.paid l).mul_left 2)
  intro h
  have z : (tally (cheap (threshold a b) h) (2*2^h) : ℝ) ≤
      (tally (active (threshold a b h) (h+1)) (2^(h+1)) : ℝ) := by exact_mod_cast tallyBound (threshold a b) h
  unfold rate IslandEscape.activeRate
  apply le_trans (div_le_div_of_nonneg_right z (by positivity))
  rw [pow_succ (2:ℝ),← div_div, mul_div_cancel₀ _ (by norm_num : (2:ℝ)≠0)]

def delayed (K n x : ℕ) :=
  Bad n x ∧ (∃ i j, run x (n+i)=run (x+1) (n+j)) ∧ ¬caught K n x
theorem forced (all : ∀ z, 0<z → Converges z) {n x K : ℕ} (u : 2^n≤x)
    (d : K<gap x n) : delayed K n x := by
  have p := lt_of_lt_of_le (Nat.two_pow_pos n) u
  obtain ⟨i,z⟩ := (reach _ n).mp (all x p)
  obtain ⟨j,w⟩ := (reach _ n).mp (all (x+1) (by omega))
  refine ⟨fun e => ?_,⟨i,j,by rw [shifted,shifted (x+1),z,w]⟩,fun q => ?_⟩
  · unfold gap at d;rw [e.2] at d;omega
  · have b := (bound u q).2
    rw [← ActiveExit.periodic] at b;omega

-- Summability of all late meetings on the control progression would
-- contradict full convergence, even with the specified growing gap.
theorem obstruction {a b : ℕ} (l : 4*b<a) (all : ∀ z, 0<z → Converges z)
    (M : ℕ → ℕ) (Z : ℕ → ℕ → ℕ) (room : ∀ h, M h≤2^(h/4)) :
    ¬Summable (rate (fun h t =>
      GuardArmFilter.Full (IslandNineBand.Q (threshold a b)) M Z h t ∧
      delayed (threshold a b h) (h+1) (2*t) ∧ delayed (threshold a b h) (h+1) (2*t+1))) := by
  have p (h t) (w : GuardArmFilter.Full (IslandNineBand.Q (threshold a b)) M Z h t) :
      delayed (threshold a b h) (h+1) (2*t) ∧ delayed (threshold a b h) (h+1) (2*t+1) := by
    have q : IslandNineBand.Q (threshold a b) h t := w.1.1.1.1.1.1.1.1
    have u : 2^(h+1)≤2*t := by rw [pow_succ'];exact Nat.mul_le_mul_left _ q.1
    obtain ⟨v,y⟩ := q.2.2.2.2.1
    exact ⟨forced all u v,forced all (by omega) y⟩
  have e : (fun h t => GuardArmFilter.Full (IslandNineBand.Q (threshold a b)) M Z h t ∧
      delayed (threshold a b h) (h+1) (2*t) ∧ delayed (threshold a b h) (h+1) (2*t+1)) =
      GuardArmFilter.Full (IslandNineBand.Q (threshold a b)) M Z := by
    funext h t;apply propext;exact ⟨And.left,fun w => ⟨w,p h t w⟩⟩
  rw [e];exact ActiveJoin.control l M Z room
#print axioms paid
#print axioms obstruction
end ActiveAfter
