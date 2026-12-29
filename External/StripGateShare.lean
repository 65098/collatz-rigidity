-- Lean 4.30.0-rc2. Compare to all live words. Count occupied phase bins, not input labels.
import StripGatePixel
namespace StripGateShare
open StripGateClock StripGatePixel CrossScale Clock24 OddCharge
open IslandPortLowShare ForestLiveRate GuardSourceTower Finset Classical
noncomputable section

def bill (P : Finset ℕ) (w : ℕ) := (P.card:ℝ)/2^w
def part (h b w : ℕ) (P : Finset ℕ) := (Good h).filter (fun x => admits b w h x P)
def portion (h b w : ℕ) (P : Finset ℕ) :=
  ((part h b w P).card:ℝ)/(livePool h).card

theorem count {h b w : ℕ} (v : valid h b w) (P : Finset ℕ) :
    (part h b w P).card ≤ 2*P.card*(livePool (h-w)).card := by
  have l : h+1-w=h-w+1 := by unfold valid span at v;omega
  apply le_trans _ (Nat.mul_le_mul_right _ (shadeSize P))
  rw [← card_product]
  apply card_le_card_of_injOn (fun x => (digit h w x,x%2^(h+1-w)))
  · intro x a
    obtain ⟨m,g⟩ := mem_filter.mp a
    have u := (mem_filter.mp (mem_filter.mp (mem_filter.mp m).1).1).2.2
    exact mem_product.mpr ⟨locate m v g,by
      rw [l]
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by positivity)),
        SummitResidue.project (OrbitBoundary.disjoint u.1 u.2 _ _)⟩⟩
  intro x _ y _ e
  have p : x/2^(h+1-w)=y/2^(h+1-w) := congrArg Prod.fst e
  have q : x%2^(h+1-w)=y%2^(h+1-w) := congrArg Prod.snd e
  have r := Nat.mod_add_div x (2^(h+1-w))
  rw [p,q,Nat.mod_add_div] at r
  exact r.symm

theorem compare {h w : ℕ} (l : 2*w≤h) :
    1+(h.sqrt:ℝ) ≤ 2*(1+((h-w).sqrt:ℝ)) := by
  have a := Nat.sqrt_le h
  have b := Nat.lt_succ_sqrt (h-w)
  have q : 1+h.sqrt≤2*(1+(h-w).sqrt) := by
    by_contra! t
    have f := Nat.mul_self_le_mul_self (show 2*((h-w).sqrt.succ) ≤ h.sqrt by omega)
    rw [mul_mul_mul_comm] at f
    omega
  exact_mod_cast q

theorem bound : ∃ C : ℝ, 0≤C ∧ ∀ {h b w : ℕ}, valid h b w →
    ∀ P, portion h b w P ≤ C*bill P w := by
  obtain ⟨C,p,g⟩ := ForestLiveRate.bound
  refine ⟨32*C,by positivity,?_⟩
  intro h b w v P
  have a : 2*w≤h := by unfold valid span at v;omega
  have u := compare a
  have y := (mul_le_mul_of_nonneg_left u
    (show 0≤mass livePool (h-w) by unfold mass;positivity)).trans
    (show mass livePool (h-w)*(2*(1+((h-w).sqrt:ℝ))) ≤ 2*C by
      rw [mul_left_comm];exact mul_le_mul_of_nonneg_left (g _) (by norm_num))
  have e : mass livePool (h-w) ≤ 16*C*mass livePool h := by
    apply le_of_mul_le_mul_right _ (by positivity : 0<1+(h.sqrt:ℝ))
    apply y.trans
    have q := mul_le_mul_of_nonneg_left (ForestLiveFloor.bound h) (mul_nonneg (by norm_num) p : 0≤2*C)
    linarith only [q]
  unfold mass at e
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)] at e
  rw [show (2:ℝ)^(h+1)=2^w*2^(h-w+1) by rw [← pow_add,show w+(h-w+1)=h+1 by omega],
    ← mul_assoc] at e
  have m := le_of_mul_le_mul_right e (by positivity : 0<(2:ℝ)^(h-w+1))
  have pos : 0<((livePool h).card:ℝ) := by
    have t := ForestTurnShare.pos h
    unfold mass at t
    rw [lt_div_iff₀ (by positivity),zero_mul] at t
    exact t
  unfold portion bill
  rw [← mul_div_assoc,div_le_div_iff₀ pos (by positivity)]
  apply (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (count v P)) (by positivity : 0≤(2:ℝ)^w)).trans
  push_cast
  linarith only [mul_le_mul_of_nonneg_left m (by positivity : 0≤2*(P.card:ℝ))]
#print axioms count
#print axioms compare
#print axioms bound
end
end StripGateShare
