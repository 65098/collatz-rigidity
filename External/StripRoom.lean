-- Lean 4.30.0-rc2. The test fits inside the same shell, for either orientation.
import StripCode
import HalfGap
namespace StripRoom
open StripExtensions IslandRestart Clock24 CrossScale IslandLadderLog StripClock
open Classical StripSigned StripClockCost StripLockGap IslandLadder SafeSources
noncomputable section

theorem short {h x i : ℕ} (l : 2^128≤h) (g : ¬badAt h x)
    (e : First (h/8) x i) : i≤6*(h/8+step h) := by
  let k := step h
  have y : 0<k := by unfold k step;positivity
  have t : 100*k≤h := by unfold k;have := StripSpan.small l;omega
  change ¬Fail k h x at g
  obtain ⟨u,q,r⟩ := StripClock.march g (by simp [First,Hit,odds] : First 0 x 0)
    (by omega) (h/8/k+1) (by
      rw [Nat.succ_mul];have := Nat.div_mul_le_self (h/8) k;omega)
  have d : h/8≤0+(h/8/k+1)*k := by
    have := Nat.mod_add_div (h/8) k;have := Nat.mod_lt (h/8) y
    rw [Nat.succ_mul,mul_comm (h/8/k)];omega
  have := StripClock.first_le e q d
  rw [Nat.succ_mul (h/8/k) k] at r
  change i≤6*(h/8+k)
  have := Nat.div_mul_le_self (h/8) k;omega

theorem orient {h x X i j : ℕ} (l : 2^128≤h) (g : ¬badAt h x) (G : ¬badAt h X)
    (n : ¬StripNoise.noise h x) (N : ¬StripNoise.noise h X)
    (a : First (h/8) x i) (b : First (h/8) X j) (s : i<j)
    (u : K i < (odds x i-odds X i)+(odds X i-odds x i)) :
    ∃ r, K i<r ∧ r≤span h ∧ h/2≤ i ∧ i+16*r≤h ∧ Start (h/8) i r x X := by
  have v := StripSpan.small l
  have k0 : 0<step h := by unfold step;positivity
  have w := StripClock.gap (place k0 g n (by omega) a) (place k0 G N (by omega) b)
  have t := short l g a
  have f := StripLockGap.order a b s.le
  have o := ChargeLanding.splitOdds X i (j-i)
  rw [Nat.add_sub_of_le s.le] at o
  refine ⟨odds X i-odds x i,by omega,by omega,HalfGap.late l g a,by omega,a,
    fun y u => b.2 y (by omega),by omega⟩

theorem room {h x : ℕ} (l : 2^128≤h) (z : x∈pool h) :
    ∃ i g, K i<g ∧ g≤span h ∧ h/2≤ i ∧ i+16*g≤h ∧
      (Start (h/8) i g x (x+1) ∨ Start (h/8) i g (x+1) x) := by
  obtain ⟨m,s⟩ := Finset.mem_filter.mp z
  have q := (Finset.mem_filter.mp m).2
  have u : ¬exception K h x := fun b => b.elim s.1 s.2
  obtain ⟨i,j,a,b,_,_,r⟩ := StripLockGap.bound (a:=5) (b:=1) l q u
  have y := (separation l q u a b).2.1
  unfold AdjacentSmall.gap at y
  rcases le_total i j with v|v
  · rw [min_eq_left v] at y
    obtain ⟨g,d,f,p,t,w⟩ := orient l (fun e => q.1.2 (.inl e)) (fun e => q.1.2 (.inr e))
      (fun e => q.2 (.inl e)) (fun e => q.2 (.inr e)) a b (by omega) y
    exact ⟨i,g,d,f,p,t,.inl w⟩
  rw [min_eq_right v,add_comm] at y
  obtain ⟨g,d,f,p,t,w⟩ := orient l (fun e => q.1.2 (.inr e)) (fun e => q.1.2 (.inl e))
    (fun e => q.2 (.inr e)) (fun e => q.2 (.inl e)) b a (by omega) y
  exact ⟨j,g,d,f,p,t,.inr w⟩
#print axioms room
end
end StripRoom
