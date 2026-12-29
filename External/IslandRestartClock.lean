-- Lean 4.30.0-rc2. Two successive first crossings.
import IslandRestart
namespace IslandRestartClock
open IslandRestart GuardClockWall GuardClockTail CrossScale Clock24 ChargeLanding

def Normal (k x : ℕ) := ∀ i≤6*k, 2*odds x i≤ i+k/12 ∧ i≤2*odds x i+k/12
theorem normal {k x H : ℕ} (a : 6*k≤H) (b : H≤10*k) (g : Good H x) : Normal k x := by
  intro i p
  have u : ¬(i+H/128<2*odds x i ∨ 2*odds x i+H/128< i) := fun e => g ⟨i,by omega,e⟩
  omega

theorem fast {k x : ℕ} (p : Normal k x) : Hit k x (6*k) := by
  have := p (6*k) le_rfl
  have w : 3^odds x (6*k)≤2^(5*k) := by
    apply le_of_pow_le_pow_left₀ (by decide : 5≠0) (by positivity)
    rw [← pow_mul,← pow_mul,mul_comm (odds x (6*k)),pow_mul 3]
    exact (Nat.pow_le_pow_left (by decide : 3^5≤(2:ℕ)^8) _).trans
      (by rw [← pow_mul];exact Nat.pow_le_pow_right (by decide) (by omega))
  unfold Hit
  exact (Nat.mul_le_mul_right _ w).trans (by rw [← pow_add,show 5*k+k=6*k by omega])

theorem cut {k x : ℕ} (p : Normal k x) :
    ∃ t≤6*k, First k x t ∧ 4*k+k/3≤t := by
  obtain ⟨t,g,f⟩ := FloorUnion.least (P:=Hit k x) ⟨_,fast p⟩
  have a := f _ (fast p)
  refine ⟨t,a,⟨g,fun j u v => (not_le_of_gt u) (f j v)⟩,?_⟩
  have v := Nat.pow_le_pow_left g 7
  rw [mul_pow,← pow_mul,← pow_mul,← pow_mul,mul_comm (odds x t),pow_mul 3] at v
  have z := (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 2^11≤(3:ℕ)^7) (odds x t))).trans v
  rw [← pow_mul,← pow_add] at z
  have w := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp z
  have := p t a
  omega

def Chain (k x : ℕ) := Normal k x ∧
  ¬Lost k (6*k) (fun y => ¬Normal k y) x ∧
  ¬Lost k (6*k) (Lost k (6*k) (fun y => ¬Normal k y)) x

def Track (k x : ℕ) := ∀ i≤14*k+2*(k/3), 2*odds x i≤ i+3*(k/12) ∧ i≤2*odds x i+3*(k/12)

theorem extend {k x : ℕ} (g : Chain k x) : Track k x := by
  obtain ⟨t,u,e,b⟩ := cut g.1
  have l : Normal k (run x t) := by
    by_contra n;exact g.2.1 ⟨t,u,e,n⟩
  obtain ⟨s,v,f,c⟩ := cut l
  have r : Normal k (run (run x t) s) := by
    by_contra n;exact g.2.2 ⟨t,u,e,s,v,f,n⟩
  intro i p
  by_cases a : i≤t
  · have := g.1 i (by omega);omega
  have := g.1 t u
  rw [← Nat.add_sub_of_le (by omega : t≤ i),splitOdds]
  by_cases w : i-t≤s
  · have := l (i-t) (by omega);omega
  have := l s v
  have := r (i-t-s) (by omega)
  rw [← Nat.add_sub_of_le (by omega : s≤ i-t),splitOdds]
  omega
#print axioms extend
end IslandRestartClock
