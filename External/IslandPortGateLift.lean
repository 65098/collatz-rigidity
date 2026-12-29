-- Lean 4.30.0-rc2. The control points really occur as first landings of ordinary sources.
import IslandPortGateControl
import IslandPortDigitExclusion
namespace IslandPortGateLift
open ForestGateFamily IslandPortGateNormal IslandPortGateLists IslandPortGateOrdinary
open IslandPortGateDest IslandPortPostFork FloorVisits CrossScale Clock24 GateTest Finset Classical Filter
noncomputable section
theorem lift {n z j : ℕ} (h : z∈ordinary n) (l : height n<j) :
    ∃ x t, 2^j≤x ∧ x<2^(j+1) ∧ Converges x ∧ 0<t ∧ t≤j+1 ∧
      Landing (2^height n) x z t ∧ odds x t=0 := by
  obtain ⟨b,_,u,c⟩ := ok h
  have v : ∃ t, 0<t ∧ t≤j+1 ∧ 2^j≤2^t*z ∧ 2^t*z<2^(j+1) := by
    rcases b.eq_or_lt with e|e
    · refine ⟨j-height n,by omega,by omega,?_⟩
      rw [e,← pow_add,Nat.sub_add_cancel l.le]
      exact ⟨le_rfl,Nat.pow_lt_pow_right (by decide) (by omega)⟩
    refine ⟨j-height n+1,by omega,by omega,?_,?_⟩
    · have w := Nat.mul_le_mul_left (2^(j-height n)) u.le
      rw [← pow_add,Nat.sub_add_cancel l.le,← mul_assoc,← pow_succ] at w
      exact w
    have w := Nat.mul_lt_mul_of_pos_left e (Nat.two_pow_pos (j-height n+1))
    rwa [← pow_add,show j-height n+1+height n=j+1 by omega] at w
  obtain ⟨t,r,m,s,g⟩ := v
  obtain ⟨a,o⟩ := IslandPortDigitExclusion.half z t
  refine ⟨2^t*z,t,s,g,(WordCover.reach _ t).mpr (by rwa [a]),r,m,⟨a,b,?_⟩,o⟩
  intro i p
  have f := (IslandPortDigitExclusion.half (2^(t-i)*z) i).1
  rw [← mul_assoc,← pow_add,Nat.add_sub_of_le p.le] at f
  rw [f]
  exact u.trans_le (Nat.mul_le_mul_right _ (show 2≤2^(t-i) from
    (show 2=2^1 by decide).le.trans (Nat.pow_le_pow_right (by decide) (by omega))))

theorem ordinaryControl : ∀ᶠ n in atTop, ∃ S : Finset ℕ, S.card=many n*(n+1) ∧
    (∀ z∈S, ready n z ∧ run z (extra n)<2^upper n ∧
      ∀ j>height n, ∃ x t, 2^j≤x ∧ x<2^(j+1) ∧ Converges x ∧ 0<t ∧ t≤j+1 ∧
        Landing (2^height n) x z t ∧ odds x t=0) ∧
    ∀ x∈S, ∀ y∈S, x≠y → Disjoint (trace (extra n+1) x) (trace (extra n+1) y) := by
  filter_upwards [IslandPortGateControl.comparison,eventually_ge_atTop 20] with n v a
  obtain ⟨S,s,c,g⟩ := v
  refine ⟨S,c,?_,g⟩
  intro z m
  obtain ⟨r,h⟩ := ok (s m)
  exact ⟨h,short a h.1 r,fun _ l => lift (s m) l⟩
#print axioms ordinaryControl
end
end IslandPortGateLift
