-- Lean 4.19.0 and 4.30.0-rc2. No density inputs.
import PrimitiveRoots
namespace PrimitiveTail
open FloorUnion FloorBand FloorVisits PrimitiveRoots CrossScale Clock24 OddCharge WordCover
open Classical

def Long (N n x : Nat) := ∃ y<N, ∃ t, n≤t ∧ run y t=x
def ShortPass (n x : Nat) := x%3≠0 ∧ ∀ y i, i<n → y%3≠0 → run y i=x → 3^odds y i≤2^i

theorem late (d k : Nat) (p : 9*k≤d) :
    20^k * tally (Long (2^d) (9*k)) (2^d) ≤ (22*(9*k+1))*(19^k*2^d) := by
  let n := 9*k
  let N := 2^d
  let Y := radius d k
  let Q := fun y => ¬Core Y n y
  have a : tally (fun x => Long N n x ∧ Core Y n x) N ≤ n*tally Q N := by
    apply sumCover _ _ (fun y x => Hit Y n y x)
    · rintro i _ ⟨⟨y,l,t,h,e⟩,c⟩
      refine ⟨y,l,?_,c,t,e⟩
      exact fun r => c.1 ⟨_,r.2,t-n,by rw [← shifted,Nat.add_sub_of_le h,e]⟩
    · intro j _ _
      simpa [tally] using visits Y n j 0 N
  have b : tally (Long N n) N ≤ (n+1)*tally Q N := by
    rw [Nat.succ_mul]
    apply Nat.le_trans _ (Nat.add_le_add_right a _)
    unfold tally
    rw [← TripleAverage.add]
    apply HubVariance.mono
    intro i _
    by_cases h : Core Y n i
    · simp [h]
    · have r : Q i := h
      simp [bit,r];split <;> split <;> omega
  have t := Nat.mul_le_mul_left (20^k) b
  rw [Nat.mul_left_comm] at t
  apply Nat.le_trans t
  apply Nat.le_trans (Nat.mul_le_mul_left _ (prefLoss k d p))
  rw [← Nat.mul_assoc]
  apply Nat.mul_le_mul_right
  unfold n;omega

theorem shortGrowth {x y i : Nat} (e : run y i=x) (g : y<x)
    (h : 3^odds y i ≤ 2^i) : x<2^(2*i) := by
  have p : 0<i := by
    by_cases t : i=0
    · rw [t,run] at e;omega
    · omega
  have odd (j : Nat) : 3^j%2=1 := by
    induction j with
    | zero => rfl
    | succ j ih => rw [Nat.pow_succ];omega
  have l : 3^odds y i + 1 ≤ 2^i := by
    have := odd (odds y i)
    cases i with
    | zero => omega
    | succ i => rw [Nat.pow_succ] at h ⊢;omega
  let m := x / 2^i
  have q : 0<2^i := Nat.pow_pos (by decide)
  have a := Nat.mod_add_div x (2^i)
  have b := Nat.mod_lt x q
  have z : x<2^i*(m+1) := by unfold m;rw [Nat.mul_succ];omega
  have u := ClockResidue.blockBound y i (m+1) (Nat.lt_trans g z)
  rw [e,Nat.mul_succ] at u
  have t := Nat.mul_le_mul_right m l
  rw [Nat.add_mul,Nat.one_mul] at t
  have f : 2^i*m≤x := by unfold m;omega
  have v : m+1≤2^i := by omega
  rw [Nat.two_mul,Nat.pow_add]
  exact Nat.lt_of_lt_of_le z (Nat.mul_le_mul_left _ v)

theorem smallError (d k : Nat) :
    tally (ShortPass (9*k)) (2^d) ≤ tally MinimalUnit (2^d) +
    tally (Long (2^d) (9*k)) (2^d) + 2^(2*(9*k)) := by
  have u : tally (fun x => x<2^(2*(9*k))) (2^d) ≤ 2^(2*(9*k)) := by
    apply cover _ (fun j i => j=i)
    · exact fun i _ t => ⟨i,t,rfl⟩
    · exact fun _ _ _ _ _ _ a b => a.symm.trans b
  apply Nat.le_trans _ (Nat.add_le_add_left u _)
  unfold tally
  rw [← TripleAverage.add,← TripleAverage.add]
  apply HubVariance.mono
  intro x l
  by_cases t : ShortPass (9*k) x
  · by_cases a : MinimalUnit x
    · simp [bit,t,a];omega
    by_cases b : Long (2^d) (9*k) x
    · simp [bit,t,b];omega
    have s : x<2^(2*(9*k)) := by
      apply Classical.byContradiction
      intro w
      apply a
      refine ⟨t.1,?_⟩
      intro y i h e
      apply Nat.le_of_not_lt
      intro g
      by_cases v : i<9*k
      · exact w (Nat.lt_of_lt_of_le (shortGrowth e g (t.2 y i v h e))
          (Nat.pow_le_pow_right (by decide) (by omega)))
      · exact b ⟨y,by omega,i,by omega,e⟩
    simp [bit,t,s]
  · simp [bit,t]
#print axioms late
#print axioms shortGrowth
#print axioms smallError
end PrimitiveTail
