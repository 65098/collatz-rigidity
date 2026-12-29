-- Lean 4.19.0 / 4.30.0-rc2. SharedTrace + MinCount + ExitDeadline.
import SharedTrace
import MinCount
import ExitDeadline
namespace SpineFan
open CrossScale Clock24 FloorRoot GateTest PrimitiveRoots PortMinimum OddCharge WordCover
open FloorUnion SharedTrace Classical FloorVisits MobileTail

def Fan (a y : Nat) := ∃ z j, Hits z a ∧ y=2^j*z

theorem forward {a y : Nat} (p : Fan a y) (s : Nat) : Fan a (run y s) := by
  obtain ⟨z,j,⟨r,h⟩,e⟩ := p
  by_cases b : s≤j
  · refine ⟨z,j-s,⟨r,h⟩,?_⟩
    rw [e,show 2^j*z=2^s*(2^(j-s)*z) by rw [← Nat.mul_assoc,← Nat.pow_add,Nat.add_sub_of_le b],
      PrimitiveRoots.halve]
  · have w : run y j=z := by rw [e,PrimitiveRoots.halve]
    exact ⟨_,0,⟨r+(s-j),rfl⟩,by rw [Nat.pow_zero,Nat.one_mul,shifted,h,← w,← shifted,
      Nat.add_sub_of_le (by omega)]⟩

theorem short (a l : Nat) (p : 0<a) :
    tally (Fan a) (2^l) ≤ l*tally (fun z => Hits z a) (2^l) := by
  apply sumCover _ _ (fun z y => ∃ j<l, y=2^j*z)
  · rintro i b ⟨z,j,⟨r,h⟩,e⟩
    have q := GateTest.pos a r p
    rw [h] at q
    have s := Nat.le_mul_of_pos_left z (Nat.pow_pos (by decide : 0<2) : 0<2^j)
    have t := Nat.le_mul_of_pos_right (2^j) q
    have u : j<l := Nat.lt_of_not_ge fun d => by
      have := Nat.pow_le_pow_right (by decide : 0<2) d
      omega
    exact ⟨z,by omega,⟨r,h⟩,j,u,e⟩
  · intro z _ _
    apply cover _ (fun j y => y=2^j*z)
    · exact fun _ _ p => p
    · intro _ _ _ _ _ _ e f;exact e.trans f.symm

theorem count (a l k : Nat) (p : 0<a) (d : 9*k≤l) :
    20^k*tally (Fan a) (2^l) ≤ l*(22*(19^k*2^l)+20^k*(9*k)) := by
  have r := traceBudget l k 1 (fun _ => a) d
  have s : tally (fun z => Hits z a) (2^l) ≤ tally (Trace 1 (fun _ => a)) (2^l) := by
    unfold tally
    apply HubVariance.mono
    intro i _
    by_cases h : Hits i a
    · have u : Trace 1 (fun _ => a) i := ⟨0,by decide,h⟩
      simp [bit,h,u]
    · simp [bit,h]
  apply Nat.le_trans (Nat.mul_le_mul_left _ (short a l p))
  rw [Nat.mul_left_comm]
  rw [Nat.mul_one] at r
  exact Nat.mul_le_mul_left _ (Nat.le_trans (Nat.mul_le_mul_left _ s) r)

-- A stronger condition than merely visiting the fan: the full prefix stays high.
def High (a B x : Nat) := ∃ t, Fan a (run x t) ∧ ∀ i<t, B<run x i

theorem project {a B x y n : Nat} (h : High a B x) (p : Landing B x y n) :
    Fan a y := by
  obtain ⟨t,u,v⟩ := h
  have b : t≤n := Nat.le_of_not_gt fun e => by
    have g := v n e;rw [p.1] at g;exact Nat.not_lt_of_ge p.2.1 g
  have q := forward u (n-t)
  rwa [← shifted,Nat.add_sub_of_le b,p.1] at q

theorem smallAncestor {z j u y n : Nat} (p : Min z j u) (e : run y n=2^j*z) :
    2*u≤3*y+1 := by
  induction n generalizing y with
  | zero =>
    have v := GateTest.unit u (Classical.choose p.2.1) p.1
    rw [Classical.choose_spec p.2.1] at v
    rw [run] at e
    have := p.2.2 y (by rwa [e]) ⟨0,e⟩
    omega
  | succ n ih =>
    rw [Nat.add_comm,shifted] at e
    change run (T y) n=_ at e
    by_cases o : y%2=0
    · have := ih e
      simp [T,o] at this
      omega
    · have := p.2.2 (T y) (by simp [T,o];omega) ⟨n,e⟩
      simp [T,o] at this;omega

def HighMinimum (a B x : Nat) :=
  ∃ z j u, Hits z a ∧ Min z j u ∧ Hits (2^j*z) x ∧
    ((x%3≠0 ∧ B<u) ∨ 3*B+1<2*u)

theorem high {a B x : Nat} (f : HighMinimum a B x) : High a B x := by
  obtain ⟨z,j,u,g,p,⟨n,e⟩,q⟩ := f
  refine ⟨n,⟨z,j,g,e⟩,?_⟩
  intro i t
  rcases q with ⟨v,l⟩|l
  · exact Nat.lt_of_lt_of_le l (MinCount.floor p v e (Nat.le_of_lt t))
  · have := smallAncestor p (y:=run x i) (n:=n-i)
      (by rw [← shifted,Nat.add_sub_of_le (by omega),e])
    omega
#print axioms count
#print axioms project
#print axioms high
end SpineFan
