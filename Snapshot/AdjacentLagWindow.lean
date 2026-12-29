-- Lean 4.19 / 4.30.0-rc2. Independent of the conjecture and any density theorem.
import SummitSlice
import GuardPeakClock
namespace AdjacentLagWindow
open CrossScale Clock24 OddCharge WordCover GateTest PrimitiveRoots Classical

def Lag (x d : Nat) := run x d=run (x+1) (d+1)
def Early (D x : Nat) := ∃ d≤D, Lag x d
def Large (z d : Nat) := 3*(3^odds z d*z)<2*(2^d*run z d)

theorem eitherSide {x d : Nat} (p : 4≤x) (h : Lag x d) :
    (odds x d<odds (x+1) (d+1) ∧ Large x d) ∨
    (odds (x+1) (d+1)≤odds x d ∧ Large (x+1) (d+1)) := by
  unfold Lag at h
  by_cases t : odds x d<odds (x+1) (d+1)
  · refine .inl ⟨t,?_⟩
    obtain ⟨v,e,_⟩ := RealWindow.offset (x+1) (d+1)
    have l := Nat.mul_le_mul_right (x+1) (Nat.pow_le_pow_right (by decide : 0<3) t)
    have u : 0<3^odds x d := Nat.pow_pos (by decide)
    rw [Nat.pow_succ',Nat.mul_assoc,Nat.mul_add (3^_),Nat.mul_one] at l
    rw [Nat.pow_succ',Nat.mul_assoc,←h] at e
    unfold Large;omega
  · have r := Nat.le_of_not_gt t
    refine .inr ⟨r,?_⟩
    obtain ⟨v,e,_⟩ := RealWindow.offset x d
    have l := Nat.mul_le_mul_right x (Nat.pow_le_pow_right (by decide : 0<3) r)
    have a := Nat.mul_le_mul_left (3^odds (x+1) (d+1)) p
    have u : 0<3^odds (x+1) (d+1) := Nat.pow_pos (by decide)
    unfold Large
    rw [Nat.pow_succ',Nat.mul_assoc 2 (2^d),←h,Nat.mul_add (3^_),Nat.mul_one]
    omega

theorem scarce {z d L : Nat} (p : 2^L≤z) (h : Large z d) :
    L+odds z d≤d := by
  unfold Large at h
  obtain ⟨v,e,w⟩ := RealWindow.offset z d
  have a : 3^odds z d*z<2*v := by omega
  have b := Nat.mul_lt_mul_of_pos_left a (Nat.two_pow_pos (odds z d))
  rw [Nat.mul_left_comm (2^_) (3^_),Nat.mul_left_comm (2^_) 2] at b
  rw [Nat.mul_add] at w
  have c : 3^odds z d*(2^odds z d*z)<3^odds z d*2^(d+1) := by
    rw [Nat.pow_succ,← Nat.mul_assoc (3^_) (2^d) 2];omega
  have y := Nat.lt_of_mul_lt_mul_left c
  have t := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left (2^odds z d) p) y
  rw [← Nat.pow_add] at t
  exact Nat.le_of_not_gt fun g => Nat.not_le_of_gt t
    (Nat.pow_le_pow_right (by decide : 0<2) (by omega))

theorem dip {z d : Nat} (h : Large z d) :
    ∃ i<d, run z i<odds z d := by
  apply Classical.byContradiction
  intro no
  have l : ∀ i<d, odds z d≤run z i :=
    fun i b => Nat.le_of_not_gt (fun v => no ⟨i,b,v⟩)
  have f := GuardPeakClock.loss d l
  have o : 0<odds z d := by
    unfold Large at h
    obtain ⟨v,e,w⟩ := RealWindow.offset z d
    by_cases t : odds z d=0
    · rw [t,Nat.pow_zero,Nat.one_mul] at e h
      simp [t] at w
      omega
    · omega
  unfold Large at h
  have v := Nat.mul_lt_mul_of_pos_left h o
  rw [Nat.mul_left_comm (odds z d) 3,Nat.mul_left_comm (odds z d) 2] at v
  rw [Nat.mul_assoc 3,Nat.mul_assoc 3] at f
  omega

theorem floor {x d L : Nat} (p : 4≤x) (b : 2^L≤x) (h : Lag x d) :
    L<d ∧ ∃ z i, (z=x ∨ z=x+1) ∧ i≤d ∧ run z i<odds z (d+(z-x)) ∧
      L+odds z (d+(z-x))≤d+(z-x) := by
  rcases eitherSide p h with ⟨_,u⟩|⟨_,u⟩
  · obtain ⟨i,l,t⟩ := dip u
    have v := GateTest.pos x i (by omega)
    have c := scarce b u
    exact ⟨by omega,x,i,.inl rfl,by omega,by simpa using t,by simpa using c⟩
  · obtain ⟨i,l,t⟩ := dip u
    have v := GateTest.pos (x+1) i (by omega)
    have c := scarce (by omega : 2^L≤x+1) u
    exact ⟨by omega,x+1,i,.inr rfl,by omega,by simpa [show x+1-x=1 by omega] using t,by simpa [show x+1-x=1 by omega] using c⟩

theorem earlyOdds {x D L k : Nat} (p : 4≤x) (b : 2^L≤x)
    (s : 9*k≤L) (u : D+1≤L+4*k) (h : Early D x) :
    odds x (9*k)≤4*k ∨ odds (x+1) (9*k)≤4*k := by
  obtain ⟨d,l,t⟩ := h
  have r := (floor p b t).1
  have le (z j : Nat) (v : 9*k≤j) : odds z (9*k)≤odds z j := by
    have f := ChargeLanding.splitOdds z (9*k) (j-9*k)
    rw [Nat.add_sub_of_le v] at f
    omega
  rcases eitherSide p t with ⟨_,a⟩|⟨_,a⟩
  · have := scarce b a
    exact .inl (Nat.le_trans (le x d (by omega)) (by omega))
  · have := scarce (by omega : 2^L≤x+1) a
    exact .inr (Nat.le_trans (le (x+1) (d+1) (by omega)) (by omega))

theorem window (k L b D : Nat) (p : 4≤b) (y : 2^L≤b) (s : 9*k≤L) (u : D+1≤L+4*k) :
    20^k * tally (fun i => Early D (b+i)) (2^(9*k)) ≤ 2*(19^k * 2^(9*k)) := by
  let Q := fun j => j≤4*k
  have t (a : Nat) := ReachSupport.ninths k a Q (.inl fun _ e => e)
  rw [Nat.two_mul]
  apply Nat.le_trans _ (Nat.add_le_add (t b) (t (b+1)))
  rw [← Nat.mul_add,← TripleAverage.add]
  apply Nat.mul_le_mul_left
  apply HubVariance.mono
  intro i _
  rw [show b+1+i=b+i+1 by omega]
  by_cases h : Early D (b+i)
  · rcases earlyOdds (by omega) (by omega : 2^L≤b+i) s u h with a|a
    · simp [Q,bit,a,h] <;> omega
    · simp [Q,bit,a,h] <;> omega
  · simp [bit,h]

theorem exclusive {x d e : Nat} (p : 0<x) (h : Lag x d) (q : run x e=run (x+1) e) :
    False := by
  have a : run x (d+e)=run (x+1) (d+1+e) := by rw [shifted,shifted (x+1),h]
  have b := nested q d
  rw [Nat.add_comm e d] at b
  rw [show d+1+e=d+e+1 by omega,run] at a
  have c := GateTest.pos (x+1) (d+e) (by omega)
  have v := b.symm.trans a
  unfold T at v;split at v <;> omega

#print axioms floor
#print axioms earlyOdds
#print axioms window
#print axioms exclusive
end AdjacentLagWindow
