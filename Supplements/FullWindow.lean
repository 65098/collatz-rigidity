import StripMinimum
namespace IntentAudit
open ChargeLanding CrossScale Clock24 GateTest WordCover OrbitWindows GuardArmLayers GuardArmStrip
open PrimitiveRoots OddCharge Filter StripMinimum

theorem endpoint_hot {t : ℕ} (q : ¬Converges (2^(t+1)+1)) :
    37*t+20 ≤ 8*odds (run (2^(t+1)+1) t) (9*t) := by
  have ht : 2 ≤ t := by
    by_contra! l
    apply q
    refine GuardArmDrift.small _ (Nat.succ_pos _) ?_
    interval_cases t <;> decide
  have u : 2^(t+1)+1 ≤ 2^((t+1)+1) := by
    have := Nat.two_pow_pos (t+1)
    rw [pow_succ 2 (t+1)]
    omega
  have b := GuardArmDrift.lower (y:=2^(t+1)+1) (Nat.succ_pos _) q u (t+9*t)
  rw [splitOdds] at b
  have e : odds (2^(t+1)+1) 2 ≤ 1 := by
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le ht
    rw [show 2+a+1 = a+3 by omega,pow_add]
    simp only [odds,run,CrossScale.T]
    split <;> omega
  have w (i : ℕ) (l : 2 ≤ i) : odds (2^(t+1)+1) i < i := by
    induction i, l using Nat.le_induction with
    | base => omega
    | succ i _ ih => rw [odds]; omega
  have := w t ht
  omega

theorem survives_all {t x : ℕ} (p : 0<x) (o : OpenEdge t x) (L : ℕ) : Strip t L x := by
  intro j
  have a := stays p (show t ≤ t+j.val by omega) o.1
  refine ⟨a,?_⟩
  have b := (AdjacentBand.lower x (t+j.val)).trans (Nat.mul_le_mul_left _ a)
  rw [← pow_succ] at b
  rcases b.eq_or_lt with e|l
  · subst x
    exact endpoint_hot o.2
  · exact hot (Nat.succ_pos _) o.2 l

theorem point {t x : ℕ} (p : 0<x) :
    ∀ᶠ L in atTop, Strip t L x ↔ OpenEdge t x := by
  by_cases a : Converges (x+1)
  · obtain ⟨j,e⟩ := a
    filter_upwards [eventually_ge_atTop j] with L l
    exact ⟨fun s => False.elim (StripMinimum.clear (J:=j) p s (by omega) j le_rfl e),
      fun o => False.elim (o.2 ⟨j,e⟩)⟩
  exact Eventually.of_forall fun L => ⟨fun s => ⟨(s ⟨0,by omega⟩).1,a⟩,
    fun o => survives_all p o L⟩

theorem full_settled (t H : ℕ) :
    ∀ᶠ L in atTop, mass t L H = ∑ h ∈ Finset.range H, limitRow t h := by
  have row (h n : ℕ) : ∀ᶠ L in atTop,
      tally (fun x => 2^h≤x ∧ Strip t L x) n =
      tally (fun x => 2^h≤x ∧ OpenEdge t x) n := by
    induction n with
    | zero => exact Eventually.of_forall fun _ => rfl
    | succ n ih =>
      have e : ∀ᶠ L in atTop, (2^h≤n ∧ Strip t L n) ↔ (2^h≤n ∧ OpenEdge t n) := by
        by_cases w : 2^h≤n
        · simpa [w] using point (t:=t) ((Nat.two_pow_pos h).trans_le w)
        exact Eventually.of_forall fun _ => by simp [w]
      filter_upwards [ih,e] with L k z
      unfold tally at *
      rw [bill,bill.eq_2 _ n,k]; simp only [z]
  induction H with
  | zero => exact Eventually.of_forall fun _ => by simp [mass]
  | succ H ih =>
    filter_upwards [ih,row H (2*2^H)] with L w e
    unfold mass at *
    rw [Finset.sum_range_succ,Finset.sum_range_succ,w,e];rfl

theorem full_minimum (t : ℕ) :
    IsLeast (Set.range (total t)) (∑ h ∈ Finset.range (t+2), limitRow t h) := by
  refine ⟨(full_settled t (t+2)).exists,?_⟩
  rintro _ ⟨L,rfl⟩
  unfold total mass
  apply Finset.sum_le_sum
  intro h _
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply HubVariance.mono
  intro x _
  by_cases e : 2^h≤x ∧ OpenEdge t x
  · have b : 2^h≤x ∧ Strip t L x :=
      ⟨e.1,survives_all ((Nat.two_pow_pos h).trans_le e.1) e.2 L⟩
    simp [bit,e,b]
  simp [bit,e]

#print axioms full_minimum
end IntentAudit
#print axioms IntentAudit.endpoint_hot
#print axioms IntentAudit.survives_all
#print axioms IntentAudit.point
#print axioms IntentAudit.full_settled
