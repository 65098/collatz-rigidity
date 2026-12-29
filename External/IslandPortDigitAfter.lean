-- Lean 4.30.0-rc2. A common gate plus a variable number of post-landing steps.
import IslandPortDigitGate
namespace IslandPortDigitAfter
open IslandPortDigitGate StripGateClock FloorVisits CrossScale Clock24 Finset Classical
noncomputable section
def clock (j : ℕ) := (7*j).log2+1
theorem wide {j : ℕ} (w : 1000000≤j) : 512*clock j≤j := by
  have z (n : ℕ) (hn : 24≤n) : 3584*(n+1)<2^n := by
    induction n,hn using Nat.le_induction with
    | base => decide
    | succ n _ ih => rw [pow_succ];omega
  have q := z (j/512) (by omega)
  have e : (7*j).log2 < j/512 :=
    (Nat.log2_lt (by omega : 7*j≠0)).mpr (by omega)
  unfold clock;omega

theorem high {x b z m d n : ℕ} (p : Landing (2^b) x z m) (w : 0<m)
    (e : 11*n+d≤b) : StripLowOdd.high (2^(11*n)) (m+d) x := by
  intro i r _
  by_cases a : i<m
  · have := (Nat.pow_le_pow_right (by decide : 0<2) (by omega : 11*n≤b)).trans_lt (p.2.2 i a)
    omega
  let u := m-1
  have l : 2^b<run x u := p.2.2 _ (by unfold u;omega)
  have h : run x u ≤ 2^(i-u)*run x i := by
    have f := OddCharge.ordered (run x u) (i-u)
    unfold OddCharge.top OddCharge.base at f
    rw [← shifted,show u+(i-u)=i by unfold u;omega] at f
    exact (Nat.le_mul_of_pos_left _ (by positivity)).trans f
  have q := (Nat.pow_le_pow_right (by decide : 0<2)
    (show i-u+11*n≤b by unfold u;omega)).trans_lt (l.trans_le h)
  rw [pow_add] at q
  have := Nat.lt_of_mul_lt_mul_left q
  omega

theorem after {j k y b z z' m t d : ℕ} (h : y∈pool j)
    (l : k<j) (w : 1000000≤j) (e : 11*clock j+d≤b) (c : b≤k)
    (p : Landing (2^b) y z m) (r : Landing (2^b) (y%2^(k+1)) z' t)
    (u : 0<m ∧ m≤6*j) (v : 0<t ∧ t≤6*k) :
    ∀ i≤m+d, ∀ s≤t+d, run y i≠run (y%2^(k+1)) s := by
  obtain ⟨a,f⟩ := mem_sdiff.mp h
  obtain ⟨o,s0,_⟩ := mem_filter.mp (mem_filter.mp (mem_filter.mp a).1).1
  have g := mem_range.mp o
  rw [← pow_succ'] at g
  have n : 7*j<2^clock j := Nat.lt_log2_self
  have a0 : 1≤clock j := Nat.succ_pos _
  intro i hi s hs hit
  rcases IslandPortDigitCut.low (n:=clock j) g s0 f (by omega) (by omega) l a0
      (by omega) (by omega) hit with ⟨i',g',o',d'⟩|⟨i',g',o',d'⟩
  · exact d'.not_ge (high p u.1 e i' (g'.trans_le hi) o')
  exact d'.not_ge (high r v.1 e i' (g'.trans_le hs) o')

theorem blockTail {q j k y z z' m t : ℕ} (h : y∈pool j)
    (a : j∈Ico (q^2) ((q+1)^2)) (c : k∈Ico (q^2) ((q+1)^2))
    (l : k<j) (w : 1000000≤k)
    (p : Landing (2^gate q) y z m) (r : Landing (2^gate q) (y%2^(k+1)) z' t)
    (u : 0<m ∧ m≤6*j) (v : 0<t ∧ t≤6*k) :
    let d := gate q-11*clock j
    j/40≤d ∧ ∀ i≤m+d, ∀ s≤t+d, run y i≠run (y%2^(k+1)) s := by
  have r0 := (gate_range a (by omega)).1
  have r1 := (gate_range c w).2
  have g := wide (j:=j) (by omega)
  dsimp only
  exact ⟨by omega,after h l (by omega) (by omega) (by omega) p r u v⟩
#print axioms after
#print axioms blockTail
end
end IslandPortDigitAfter
