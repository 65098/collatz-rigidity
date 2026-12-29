-- Lean 4.30.0-rc2. Uses ForestFast and the common active-prefix count from StripBillRange.
import StripBillBlock
import ForestFast
namespace StripReturn
open GuardSourceTower GuardBloomCost IslandPortEarliestFee GateTest CrossScale Classical
noncomputable section

def edge (f : ℕ → ℕ) (n : ℕ) := (f n)^2+1
def band (S : Pool) (f : ℕ → ℕ) (n j : ℕ) :=
  if edge f n≤j ∧ j<edge f (n+1) then S j else ∅
def many (S : Pool) (f q : ℕ → ℕ) (j y : ℕ) :=
  ∃ n, edge f n≤j ∧ j<edge f (n+1) ∧ q n < (visits (band S f n) j y).card
def few (S : Pool) (f q : ℕ → ℕ) (j : ℕ) := (S j).filter (fun y => ¬many S f q j y)
def cost (f q : ℕ → ℕ) (n : ℕ) := ((q n:ℝ)+1)/(f n:ℝ)

theorem split {y : ℕ} (u : 0<y) (l : OrbitWindows.Boundary y) : ActiveExit.splitExit 1 y := by
  have b : ∃ i, run y i=1 := l.1
  let i := Nat.find b
  have h : FloorVisits.Landing 1 y 1 i := by
    refine ⟨Nat.find_spec b,le_rfl,?_⟩
    intro j p
    have k : run y j ≠ 1 := Nat.find_min b p
    have := GateTest.pos y j u
    omega
  refine ⟨1,0,Clock24.odds y i,1,by decide,?_⟩
  intro e
  have z := e.mp ⟨1,i,0,h,⟨rfl,by unfold InverseExit.High;decide,fun _ g => by omega⟩,rfl⟩
  obtain ⟨a,j,t,p,v,_⟩ := z
  apply l.2
  exact ⟨j+t,by rw [Clock24.shifted,p.1,v.1]⟩

theorem inside {S : Pool} (p : ∀ j, S j⊆DepthPool.pool j) (f : ℕ → ℕ) (n : ℕ) :
    StripBillRange.inside (band S f n) 1 (f n) := by
  have k {j y} (v : y∈band S f n j) : y∈DepthPool.pool j ∧ edge f n≤j := by
    unfold band at v
    split at v
    next h => exact ⟨p j v,h.1⟩
    simp at v
  refine ⟨fun j _ v => fitsPool j (k v).1,?_⟩
  intro j y v
  have z := (Finset.mem_filter.mp (Finset.mem_filter.mp
    (Finset.mem_filter.mp (k v).1).1).1).2.1.1
  exact ⟨(k v).2,z.1,split ((Nat.two_pow_pos _).trans_le z.1) z.2⟩

theorem paid {S : Pool} (p : ∀ j, S j⊆DepthPool.pool j) {f q : ℕ → ℕ}
    (a : StrictMono f) (b : ∀ n, 1≤f n) (s : Summable (cost f q)) :
    Summable (mass (few S f q)) := by
  obtain ⟨C,c,d⟩ := ActiveWalk.allBad
  let P := few S f q
  have step (n) : total P (edge f (n+1)) ≤ total P (edge f n)+C*cost f q n := by
    let A := band S f n
    have l : (f n)^2≤edge f (n+1) := (Nat.pow_le_pow_left (a.monotone (Nat.le_succ n))
      2).trans (Nat.le_succ _)
    have y := StripBillRange.rare (inside p f n) (q n) _ l
    have g : total (low A (q n)) (edge f (n+1)) ≤ C*cost f q n := by
      apply y.trans
      unfold cost
      rw [← mul_div_assoc C,le_div_iff₀ (by exact_mod_cast (b n) : 0<(f n:ℝ))]
      linarith only [mul_le_mul_of_nonneg_left (d _ (b n)) (by positivity : 0≤(q n:ℝ)+1)]
    apply le_trans _ (add_le_add le_rfl g)
    unfold total
    rw [← Finset.sum_range_add_sum_Ico _ (show edge f n≤edge f (n+1) by
      unfold edge;exact Nat.succ_le_succ (Nat.pow_le_pow_left (a.monotone (Nat.le_succ n)) 2))]
    apply add_le_add le_rfl
    apply Finset.sum_le_sum_of_subset_of_nonneg
      (show Finset.Ico (edge f n) (edge f (n+1))⊆Finset.range (edge f (n+1)) from
        fun _ v => Finset.mem_range.mpr (Finset.mem_Ico.mp v).2)
      (fun _ _ _ => by unfold mass;positivity) |>.trans' ?_
    apply Finset.sum_le_sum
    intro j v
    obtain ⟨r,t⟩ := Finset.mem_Ico.mp v
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro y u
    obtain ⟨m,w⟩ := Finset.mem_filter.mp u
    refine Finset.mem_filter.mpr ⟨by simpa [A,band,r,t] using m,le_of_not_gt fun z => ?_⟩
    exact w ⟨n,r,t,z⟩
  have z (n) : total P (edge f n) ≤ total P (edge f 0)+C*∑ i∈Finset.range n, cost f q i := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ];linarith [step n]
  apply summable_of_sum_range_le (c:=total P (edge f 0)+C*∑' i, cost f q i)
    (fun i => by unfold mass;positivity)
  intro n
  have v : n≤edge f n := (a.id_le n).trans (by unfold edge;have k := Nat.pow_le_pow_right (show 0<f n from b n) (by decide : 1≤2);rw [pow_one] at k;exact k.trans (Nat.le_succ _))
  apply le_trans _ ((z n).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (s.sum_le_tsum _ (fun i _ => by unfold cost;positivity)) c)))
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono v) (fun _ _ _ => by unfold mass;positivity)
#print axioms paid
end
end StripReturn
