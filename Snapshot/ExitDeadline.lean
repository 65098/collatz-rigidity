-- Lean 4.19.0. Core snapshot with MobileTail, InverseExit and PrimitiveRoots.
import MobileTail
import InverseExit
namespace ExitDeadline
open CrossScale Clock24 FloorVisits MobileTail FloorBand FloorUnion PrimitiveRoots
open OddCharge WordCover Classical

-- Heights are strict (x < 2^h); Landing uses an inclusive threshold.
def Late (N n h i : Nat) := ∀ t≤n, 2^h ≤ run (N+i) t

theorem falling {h k : Nat} (p : 9*k≤h) :
    radius h k ≤ 2^(h+1-k) := by
  unfold radius
  rw [Nat.pow_mul]
  have e := Nat.pow_le_pow_left (show 3^5≤2^8 by decide) k
  apply Nat.le_trans (Nat.mul_le_mul_right _ e)
  rw [← Nat.pow_mul,← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

def Broken (N n h k i : Nat) := ∃ z,
  Arrive (2^h-1) n N z i ∧ ¬Core (radius h k) (9*k) z

theorem split {h k N n i : Nat} (p : 9*k≤h)
    (l : Late N (n+9*k) (h+1-k) i) :
    Late N n h i ∨ Broken N n h k i := by
  by_cases first : ∃ t, run (N+i) t < 2^h
  · obtain ⟨t,e,g⟩ := least first
    by_cases b : t≤n
    · right
      refine ⟨run (N+i) t,⟨t,b,rfl,by omega,?_⟩,?_⟩
      · intro j r
        have u := g j
        omega
      · intro m
        have v := m.2
        rw [← shifted] at v
        have w := l (t+9*k) (by omega)
        have := falling p
        omega
    · exact .inl (fun j a => Nat.le_of_not_gt (fun q => b (Nat.le_trans (g j q) a)))
  · exact .inl (fun j _ => Nat.le_of_not_gt (fun q => first ⟨j,q⟩))

theorem brokenCount (N n h k W : Nat) (p : 9*k≤h)
    (cap : 2*n≤2^h-1) (size : n*(2*N)<(2^h-1)*W) :
    20^k*tally (Broken N n h k) N ≤ 2*W*(n+1)*(22*(19^k*2^h)) := by
  have a : tally (Broken N n h k) N ≤ 2*W*(n+1)*
      tally (fun z => ¬Core (radius h k) (9*k) z) (2^h) := by
    apply sumCover _ _ (Arrive (2^h-1) n N)
    · rintro i _ ⟨z,f,g⟩
      obtain ⟨t,b,e⟩ := f
      have := e.2.1
      have := Nat.pow_pos (by decide : 0<2) (n:=h)
      exact ⟨z,by omega,g,t,b,e⟩
    · intro j _ _
      exact perTarget _ _ _ _ _ cap size
  have b := Nat.mul_le_mul_left (20^k) a
  rw [Nat.mul_left_comm] at b
  exact Nat.le_trans b (Nat.mul_le_mul_left _ (prefLoss _ _ p))

theorem width {D h n : Nat} (g : h≤D) (u : 1≤h) :
    n*(2*2^D)<(2^h-1)*((4*n+1)*2^(D-h)) := by
  have a : 2≤2^h := Nat.le_trans (by decide : 2≤2^1) (Nat.pow_le_pow_right (by decide) u)
  have b := Nat.mul_le_mul_right n (show 2*2^h≤4*(2^h-1) by omega)
  rw [Nat.mul_assoc 4, Nat.mul_comm (2*2^h),Nat.mul_left_comm 4] at b
  have c : n*(2*2^h)<(2^h-1)*(4*n+1) := by rw [Nat.mul_add];omega
  have d := Nat.mul_lt_mul_of_pos_right c (Nat.pow_pos (by decide : 0<2) (n:=D-h))
  rwa [Nat.mul_assoc, Nat.mul_assoc 2, ← Nat.pow_add, Nat.add_sub_of_le g, Nat.mul_assoc] at d

def budget (D k t : Nat) := 44*(4*t+1)*(t+1)*(19^k*2^D)

theorem stage (D n h k T : Nat) (p : 9*k≤h) (u : 1≤h) (v : h≤D+1)
    (cap : 2*T<2^h) (b : n≤T) :
    20^k*tally (Late (2^D) (n+9*k) (h+1-k)) (2^D)
    ≤ 20^k*tally (Late (2^D) n h) (2^D) + budget (D+1) k T := by
  have a : tally (Late (2^D) (n+9*k) (h+1-k)) (2^D) ≤
      tally (Late (2^D) n h) (2^D) + tally (Broken (2^D) n h k) (2^D) := by
    unfold tally
    rw [← TripleAverage.add]
    apply HubVariance.mono
    intro i _
    by_cases x : Late (2^D) (n+9*k) (h+1-k) i
    · rcases split p x with e|e <;> simp [bit,x,e]
    · simp [bit,x]
  have s := Nat.mul_le_mul_left (20^k) a
  rw [Nat.mul_add] at s
  refine Nat.le_trans s (Nat.add_le_add_left ?_ _)
  refine Nat.le_trans (brokenCount _ _ _ _ _ p (by omega) (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left n (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) (Nat.le_succ D)))) (width v u))) ?_
  have e : 2*((4*n+1)*2^(D+1-h))*(n+1)*(22*(19^k*2^h))=budget (D+1) k n := by
    unfold budget
    rw [show 44=2*22 by decide, show 2^(D+1)=2^(D+1-h)*2^h from by rw [← Nat.pow_add,Nat.sub_add_cancel v]]
    ac_rfl
  rw [e]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul
    (Nat.mul_le_mul_left _ (by omega)) (by omega))

end ExitDeadline

namespace ExitDeadline
open CrossScale Clock24 FloorVisits MobileTail FloorBand FloorUnion PrimitiveRoots
open OddCharge WordCover Classical

theorem schedule (D k m T : Nat) (p : 2≤k)
    (depth : m*(k-1)+9*k≤D+1) (cap : 2*T<2^(D+1-m*(k-1))) (enough : m*(9*k)≤T) :
    20^k*tally (Late (2^D) (m*(9*k)) (D+1-m*(k-1))) (2^D)
    ≤ m*budget (D+1) k T := by
  induction m with
  | zero =>
    have g : tally (Late (2^D) 0 (D+1)) (2^D)=0 := by
      apply Nat.eq_zero_of_le_zero
      conv => rhs; rw [← Competition.empty (2^D)]
      unfold tally
      apply HubVariance.mono
      intro i a
      have h : ¬Late (2^D) 0 (D+1) i := by
        intro r
        have t := r 0 (by omega)
        rw [run,Nat.pow_succ] at t
        omega
      simp [bit,h]
    simp [g]
  | succ m ih =>
    rw [Nat.succ_mul m] at depth cap enough
    rw [Nat.succ_mul m (9*k),Nat.succ_mul m (k-1),show D+1-(m*(k-1)+(k-1))=D+1-m*(k-1)+1-k by omega,
      Nat.succ_mul m (budget (D+1) k T)]
    have a : 2*T<2^(D+1-m*(k-1)) :=
      Nat.lt_of_lt_of_le cap (Nat.pow_le_pow_right (by decide) (by omega))
    exact Nat.le_trans (stage _ _ _ _ _ (by omega) (by omega) (by omega) a (by omega))
      (Nat.add_le_add_right (ih (by omega) a (by omega)) _)

-- A deadline at ANY larger cutoff inherits the same exception set.
theorem firstOrLate {D n h i B : Nat} (cut : 2^h≤B+1) :
    (∃ z, Arrive B n (2^D) z i) ∨ Late (2^D) n h i := by
  by_cases l : Late (2^D) n h i
  · exact .inr l
  have q : ∃ t, t≤n ∧ run (2^D+i) t≤B := by
    apply Classical.byContradiction
    intro g
    apply l
    intro t r
    exact Nat.le_of_not_gt (fun u => g ⟨t,r,by omega⟩)
  obtain ⟨t,⟨r,e⟩,f⟩ := least q
  exact .inl ⟨_,t,r,rfl,e,fun j u => Nat.lt_of_not_ge (fun w =>
    (Nat.not_le_of_lt u) (f j ⟨by omega,w⟩))⟩

#print axioms schedule
#print axioms firstOrLate
end ExitDeadline
