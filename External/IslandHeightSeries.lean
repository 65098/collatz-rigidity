-- Lean 4.30.0-rc2
import IslandHeight
import GuardArmWalk
import ActiveExit
namespace IslandHeightSeries
open CrossScale Clock24 GateTest IslandHeight GuardArmWalk GuardRunStack
open AdjacentSmall Classical PrimitiveRoots WordCover
noncomputable section

def w (h x : ℕ) : ℝ := (1/2:ℝ)^odds x h
theorem step (h x : ℕ) : w (h+1) x+w (h+1) (2^h+x)=3/2*w h x := by
  have u := DeepFork.shadow x 1 h
  have o : 3^odds x h%2=1 := by rw [Nat.pow_mod];simp
  unfold w
  rw [Nat.add_comm (2^h) x,← Nat.mul_one (2^h),odds,odds.eq_2 _ h,u.1,u.2,mul_one]
  rcases show (run x h%2=0 ∧ (run x h+3^odds x h)%2=1) ∨
    (run x h%2=1 ∧ (run x h+3^odds x h)%2=0) by omega with ⟨a,b⟩|⟨a,b⟩ <;>
    rw [a,b,pow_add,pow_add] <;> ring

theorem moment (h : ℕ) : ∑ x ∈ Finset.range (2^h), w h x=(3/2:ℝ)^h := by
  induction h with
  | zero => simp [w,odds]
  | succ h ih =>
    rw [pow_succ,mul_two,Finset.sum_range_add,← Finset.sum_add_distrib]
    simp_rw [step]
    rw [← Finset.mul_sum,ih,pow_succ']

def Rare (D : ℕ → ℕ) (h x : ℕ) := 2^h≤x ∧ 2≤x ∧
  ∃ t≤h, Close x t (D h) ∧ odds x t≠odds (x+1) t

theorem bill (D : ℕ → ℕ) (h : ℕ) :
    rate (Rare D) h ≤ 12*D h*(3/4:ℝ)^h := by
  have a : (tally (Rare D h) (2*2^h):ℝ) ≤
      6*D h*∑ x ∈ Finset.range (2^(h+1)), w h x := by
    rw [asSum,pow_succ',Finset.mul_sum]
    apply Finset.sum_le_sum
    intro x _
    by_cases p : Rare D h x
    · simp only [bit,if_pos p,Nat.cast_one,w,div_pow,one_pow,← mul_div_assoc,mul_one]
      rw [le_div_iff₀ (by positivity),one_mul]
      obtain ⟨l,q,t,u,c,e⟩ := p
      exact_mod_cast cost l q u c e
    simp only [bit,if_neg p,Nat.cast_zero,w];positivity
  have e (x : ℕ) : w h (2^h+x)=w h x := by
    unfold w;rw [Nat.add_comm,← Nat.mul_one (2^h),(DeepFork.shadow _ _ _).1]
  rw [pow_succ,mul_two,Finset.sum_range_add] at a
  simp_rw [e,moment] at a
  apply le_trans (div_le_div_of_nonneg_right a (show 0≤(2:ℝ)^h by positivity))
  rw [show (3/4:ℝ)=3/2/2 by norm_num,div_pow (3/2:ℝ)]
  exact le_of_eq (by ring)

theorem rare (D : ℕ → ℕ) (s : Summable (fun h => (D h:ℝ)*(3/4:ℝ)^h)) :
    Summable (rate (Rare D)) := by
  apply Summable.of_nonneg_of_le (fun h => by unfold rate;positivity) _ (s.mul_left 12)
  intro h
  rw [← mul_assoc]
  exact bill D h

def Paid (R : ℕ → ℕ) (h x : ℕ) := 2^h≤x ∧ run x h≠run (x+1) h ∧ gap x h≤R h

theorem paid {a b : ℕ} (l : 4*b<a) :
    Summable (rate (Paid (ActiveWalk.window a b))) := by
  apply Summable.of_nonneg_of_le (fun h => by unfold rate;positivity) _ (ActiveWalk.Sharp.power l)
  intro h
  unfold rate ActiveWalk.rate
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  rw [← Nat.one_mul (tally (active _ _) _)]
  apply sumCover _ _ (fun i x => x=2^h+i)
  · rintro x u ⟨q,e,m⟩
    rw [ActiveExit.periodic] at m
    have f := Nat.mod_add_div x (2^h)
    have t : x/2^h=1 := by
      apply Nat.div_eq_of_lt_le <;> omega
    rw [t,mul_one] at f
    exact ⟨_,Nat.mod_lt x (Nat.two_pow_pos h),⟨SummitResidue.project e,m⟩,by omega⟩
  intro y _ _
  apply FloorUnion.cover _ (fun _ x => x=2^h+y)
  · exact fun _ _ e => ⟨0,by decide,e⟩
  exact fun _ _ _ _ _ _ a b => a.trans b.symm

theorem monoOdds (x t h : ℕ) (u : t≤h) : odds x t≤odds x h := by
  induction h,u using Nat.le_induction with
  | base => exact le_rfl
  | succ h _ ih => rw [odds];omega

def Near (R D : ℕ → ℕ) (h x : ℕ) := 2^h≤x ∧ 2≤x ∧ run x h≠run (x+1) h ∧
  ∃ t≤h, h≤t+R h ∧ Close x t (D h)

theorem split {R D : ℕ → ℕ} {h x : ℕ} (p : Near R D h x) : Rare D h x ∨ Paid R h x := by
  obtain ⟨q,l,e,t,u,v,c⟩ := p
  by_cases w : odds x t=odds (x+1) t
  · right
    refine ⟨q,e,?_⟩
    have := monoOdds x t h u
    have := monoOdds (x+1) t h u
    have := remain x t h u
    have := remain (x+1) t h u
    unfold gap;omega
  exact .inl ⟨q,l,t,u,c,w⟩

theorem near {a b : ℕ} (l : 4*b<a) (D : ℕ → ℕ)
    (s : Summable (fun h => (D h:ℝ)*(3/4:ℝ)^h)) :
    Summable (rate (Near (ActiveWalk.window a b) D)) := by
  apply Summable.of_nonneg_of_le (fun h => by unfold rate;positivity) _ ((rare D s).add (paid l))
  intro h
  unfold rate
  rw [← add_div,← Nat.cast_add]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  generalize 2*2^h=n
  unfold tally
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [OddCharge.bill,OddCharge.bill,OddCharge.bill]
    have m : bit (Near (ActiveWalk.window a b) D h n) ≤
        bit (Rare D h n)+bit (Paid (ActiveWalk.window a b) h n) := by
      unfold bit;split_ifs <;> first | omega | solve_by_elim [split,Or.elim]
    omega
#print axioms near
end
end IslandHeightSeries
