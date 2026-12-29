-- Lean 4.30.0-rc2. All remaining tests on outputs with polynomial size.
import IslandLadderLog
namespace IslandLadderPort
open IslandRestart IslandRestartMass IslandLadder IslandLadderLog IslandLadderMass
open GuardArmStrip GuardRunStack CrossScale Clock24 GateTest PrimitiveRoots Classical
open WordCover

theorem ceiling {h k x d : ℕ} (g : ¬Fail k h x) (p : 0<k) (a : d+7*k≤h) :
    ∃ t≤6*h, First d x t := by
  let n := d/k+1
  have l : d≤n*k := by
    have := Nat.mod_add_div d k
    have := Nat.mod_lt d p
    unfold n;rw [Nat.succ_mul,mul_comm (d/k)];omega
  have r : n*k+6*k≤h := by
    have := Nat.div_mul_le_self d k
    unfold n;rw [Nat.succ_mul];omega
  obtain ⟨u,f,q,_⟩ := ladder g n r
  have b : Hit d x u := (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right
    (by decide : 0<2) l)).trans f.1
  obtain ⟨t,z,m⟩ := FloorUnion.least (P:=Hit d x) ⟨_,b⟩
  have := m _ b
  exact ⟨t,by omega,z,fun j e w => (not_le_of_gt e) (m _ w)⟩

def Port (h d T L y : ℕ) := 2^h≤2^(d+1)*y ∧
  ∀ j, run y j=1 → 5*(T+L)+16≤4*(6*h+j)

theorem push {h k d T L x : ℕ} (g : ¬Fail k h (x+1)) (p : 0<k) (a : d+7*k≤h)
    (l : 2^h≤x) (s : Strip T L x) : Lost d (6*h) (Port h d T L) (x+1) := by
  obtain ⟨t,w,f⟩ := ceiling g p a
  refine ⟨t,w,f,?_,?_⟩
  · have r := before f
    have z := (Nat.mul_le_mul_left (3^odds (x+1) t) (show 2^h≤x+1 by omega)).trans
      ((OddCharge.ordered (x+1) t).trans (Nat.mul_le_mul_right (run (x+1) t) r))
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<3^odds (x+1) t)
    rw [pow_succ',← mul_assoc,← mul_assoc,mul_comm (3^_) 2,mul_assoc 2]
    exact z
  intro j e
  have u := (ends s (by have := Nat.two_pow_pos h;omega)).2 (t+j) (by rw [shifted];exact e)
  omega

def sent (k T L h x : ℕ) := 2^h≤x ∧ Strip T L x ∧ ¬Fail k h (x+1)

theorem count {h k d T L : ℕ} (p : 0<k) (a : d+7*k≤h) (b : 6*h≤2^(6*k)) :
    tally (sent k T L h) (2*2^h) ≤
    (6*h+1)*(6*h*2^d+1)*tally (Port h d T L) (2^(h+3-d)) := by
  have c : 2^(h+1)+1+6*h*2^d≤2^d*2^(h+3-d) := by
    have w := Nat.mul_le_mul_right (2^d) b
    rw [← pow_add] at w
    have z := Nat.pow_le_pow_right (by decide : 0<2) (show 6*k+d≤h by omega)
    rw [← pow_add,Nat.add_sub_of_le (by omega : d≤h+3),pow_add 2 h 3,pow_succ 2 h]
    have := Nat.two_pow_pos h
    omega
  apply le_trans _ (IslandRestart.count _ _ _ _ _ c)
  rw [← Nat.one_mul (tally (Lost _ _ _) _)]
  apply sumCover _ _ (fun y x => y=x+1)
  · rintro x r ⟨l,s,g⟩
    exact ⟨_,by rw [pow_succ'];omega,push g p a l s,rfl⟩
  intro y _ _
  apply FloorUnion.cover _ (fun _ x => y=x+1)
  · exact fun x _ e => ⟨0,by decide,e⟩
  intro _ _ _ _ _ _ e f;omega
#print axioms count
#print axioms ceiling

theorem shiftPaid : Summable (rate (fun h x => badAt h (x+1))) := by
  apply Summable.of_nonneg_of_le (fun h => by unfold rate;positivity) _
    (IslandLadderLog.paid.add (summable_geometric_of_lt_one
      (by norm_num : (0:ℝ)≤1/2) (by norm_num)))
  intro h
  have c (n : ℕ) : tally (fun x => badAt h (x+1)) n ≤ tally (badAt h) (n+1) := by
    unfold tally
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      rw [OddCharge.bill,OddCharge.bill.eq_2 _ (n+1)]
      exact Nat.add_le_add_right ih _
  have e : tally (fun x => badAt h (x+1)) (2*2^h)≤tally (badAt h) (2*2^h)+1 := by
    apply (c _).trans
    unfold tally;rw [OddCharge.bill]
    apply Nat.add_le_add_left
    unfold bit;split <;> omega
  unfold rate
  rw [div_pow,one_pow,← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast e
#print axioms shiftPaid
end IslandLadderPort
