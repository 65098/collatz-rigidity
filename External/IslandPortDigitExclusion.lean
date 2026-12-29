-- Lean 4.30.0-rc2. Any number of odd-to-odd arcs, no upper bound on halving runs.
import IslandPortDigitLong
namespace IslandPortDigitExclusion
open IslandPortDigitLong IslandPortLowShare CrossScale Clock24 GateTest
noncomputable section
inductive Chain : ℕ → ℕ → ℕ → Prop where
  | nil (x) : Chain 0 x x
  | arc {x y z e k} : x%2=1 → 3*x+1=2^(e+1)*y → Chain k y z → Chain (k+1) x z

theorem half (y e : ℕ) : run (2^e*y) e=y ∧ odds (2^e*y) e=0 := by
  induction e with
  | zero => simp [run,odds]
  | succ e ih =>
    rw [Nat.add_comm e 1,shifted,ChargeLanding.splitOdds]
    have h : 2^(e+1)*y=2*(2^e*y) := by rw [pow_succ',mul_assoc]
    have r : run (2^(e+1)*y) 1=2^e*y := by rw [run,run,h];unfold T;split <;> omega
    have s : odds (2^(e+1)*y) 1=0 := by rw [odds,odds,run,h];omega
    rwa [Nat.add_comm 1 e,r,s,zero_add]

theorem realize {k x z : ℕ} (p : Chain k x z) : ∃ n, run x n=z ∧ odds x n=k := by
  induction p with
  | nil x => exact ⟨0,rfl,rfl⟩
  | @arc x y z e k a b _ ih =>
    obtain ⟨n,h,l⟩ := ih
    have r : run x 1=2^e*y := by
      rw [pow_succ',mul_assoc] at b
      rw [run,run];unfold T;split <;> omega
    have s : odds x 1=1 := by rw [odds,odds,run,a]
    obtain ⟨u,v⟩ := half y e
    exact ⟨1+e+n,by rw [shifted,shifted x 1 e,r,u,h],
      by rw [ChargeLanding.splitOdds,ChargeLanding.splitOdds x 1 e,shifted x 1 e,r,s,u,v,l];omega⟩

theorem exclude {h i z c t k w : ℕ} (r : row h i z c) (a : t≤2*h+1-i)
    (b : k≤h) (l : w≤2^(h/10)) :
    ¬Chain k (run (out z i c) t) w := by
  intro p
  obtain ⟨n,v,e⟩ := realize p
  exact (r.2.2 t a n (v.le.trans l)).not_ge (e.le.trans b)
theorem two {h i z c t w v a b : ℕ} (r : row h i z c) (p : t≤2*h+1-i)
    (l : 2≤h) (g : w≤2^(h/10)) (u : run (out z i c) t%2=1) (q : v%2=1)
    (s : 3*run (out z i c) t+1=2^(a+1)*v) (e : 3*v+1=2^(b+1)*w) : False :=
  exclude r p l g (.arc u s (.arc q e (.nil _)))
theorem cross {h h' i z c c' : ℕ} (r : row h i z c) (s : row h' i z c') :
    ∀ m n, run (out z i c) m≠run (out (z+1) i c') n :=
  OrbitBoundary.disjoint r.1 s.2.1
#print axioms exclude
#print axioms two
#print axioms cross
end
end IslandPortDigitExclusion
