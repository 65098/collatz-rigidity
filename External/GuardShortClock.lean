-- Lean 4.30.0-rc2. In a 6/5 height window, the complete child grid is visible at the parent.
import GuardShortForest
namespace GuardShortClock
open GuardShortForest IslandLadderLog IslandRestart Clock24 IslandLadder IslandPortShear
open IslandPortMulti GuardSourceGrid StripClockCost Classical
noncomputable section

theorem fast {h x D t : ℕ} (l : 2^128≤h) (f : ¬badAt h x) (a : D≤h/8)
    (e : First D x t) : 100*t≤81*h := by
  let k := step h
  have b := StripSpan.small l
  have p : 0<k := by unfold k step;positivity
  have v : 100*k≤h := by unfold k;omega
  change ¬Fail k h x at f
  obtain ⟨u,q,r⟩ := StripClock.march f (by simp [First,Hit,odds] : First 0 x 0)
    (by omega) (D/k+1) (by
      rw [Nat.succ_mul (D/k) k];have := Nat.div_mul_le_self D k;omega)
  have d : D≤0+(D/k+1)*k := by
    have := Nat.mod_add_div D k;have := Nat.mod_lt D p
    rw [Nat.succ_mul (D/k) k,mul_comm (D/k)];omega
  have := StripClock.first_le e q d
  rw [Nat.succ_mul (D/k) k] at r
  have := Nat.div_mul_le_self D k;omega

theorem project {N h x D i j : ℕ} (l : 2^128≤h) (b : 5*h≤6*N)
    (m : keep h x) (a : D≤h/8) (p : First D x i) (q : First D (x+1) j) :
    250*max i j≤243*N ∧ First D (x%2^N) i ∧ First D (x%2^N+1) j ∧
    skew x D i j=skew (x%2^N) D i j := by
  have s := fast l (fun z => m.1.2 (.inl z)) a p
  have t := fast l (fun z => m.1.2 (.inr z)) a q
  have f := BranchLift.first_iff (D:=D) (x%2^N) (x/2^N) (show i≤N by omega)
  have g := BranchLift.first_iff (D:=D) (x%2^N+1) (x/2^N) (show j≤N by omega)
  have u := BranchLift.invariant (D:=D) (x%2^N) (x/2^N) (show i≤N by omega)
  have v := BranchLift.invariant (D:=D) (x%2^N+1) (x/2^N) (show j≤N by omega)
  rw [Nat.mod_add_div] at f u
  rw [add_right_comm _ 1,Nat.mod_add_div] at g v
  exact ⟨by omega,f.mp p,g.mp q,by unfold skew;rw [u,v]⟩

def Visible (x y h : ℕ) := ∀ D≤h/8, ∀ i j, First D y i → First D (y+1) j →
    First D x i ∧ First D (x+1) j ∧ skew y D i j=skew x D i j

theorem group {E H w Q d h x r j A} (l : 2^128≤h) (b : 5*H≤6*h)
    (u : Group E H w Q d h x r j A) (s : x<2^(h+1)) :
    ∀ y∈A, Visible x y j := by
  intro y v D a i k p q
  obtain ⟨t,m,_,_⟩ := u.2.2.2 y v
  have g := (Finset.mem_filter.mp (Finset.mem_filter.mp
    (Finset.mem_filter.mp (inside t).2.1).1).1).2
  have z := project (N:=h+1) (by have := u.1;omega) (by have := u.2.1;omega) g a p q
  have f := Nat.mod_mod_of_dvd y (Nat.pow_dvd_pow 2 (Nat.le_add_right (h+1) w))
  rw [m,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt s] at f
  rw [← f] at z
  exact z.2

theorem child {E H w Q d h x} (l : 2^128≤h) (b : 5*H≤6*h)
    (m : x∈forest E H w Q (d+1) h) (r : ℕ) (p : r<2^w) :
    ∃ j A, Group E H w Q d h x r j A ∧ ∀ y∈A, Visible x y j := by
  obtain ⟨j,A,v⟩ := branch m p
  exact ⟨j,A,v,group l b v (Finset.mem_range.mp (GuardBloomCost.fitsPool h (inside m).2.1))⟩
#print axioms project
#print axioms child
end
end GuardShortClock
