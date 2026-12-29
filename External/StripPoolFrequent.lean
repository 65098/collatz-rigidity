-- Lean 4.30.0-rc2. A pair of tables sharing many words, even after deleting a long final block per word.
import StripPoolOverlap
namespace StripPoolFrequent
open GuardDualTable GuardLinkFan ForestGateFamily Finset Classical GateTest Filter
open StripPoolSample StripPoolPolicy IslandPortRatioPoolWord ForestPoolPairs
open IslandPortRatioPalette IslandPortRatioOrdered StripPoolBlind StripPoolOverlap
noncomputable section
variable {n : ℕ}
def lower (n : ℕ) := 2^(97*height n/100-1)
def common (n : ℕ) := 2^(939*height n/1000)
def later (n : ℕ) := 2^(height n/100)
theorem budget (a : 2^128≤n) {v} (p : 2^(46*height n/1000)<v) :
    lower n≤N n-1 ∧ num n*2<common n ∧
    2*(2^bits n*later n)≤v*lower n ∧
    4*(2^bits n*(common n*v+lower n))<v*lower n^2 := by
  have b : 100000≤height n ∧ 2000*((n+2)^6-(n+1)^6+1)≤height n := by
    have l : 1000000≤n := by omega
    unfold height;rw [Nat.le_div_iff_mul_le (by decide : 0<10),Nat.le_div_iff_mul_le (by decide : 0<10)]
    clear a p
    obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le l
    ring_nf;omega
  have c : bits n≤height n+((n+2)^6-(n+1)^6)+1 := by unfold bits cut;omega
  have e : lower n ≤ common n*v := by
    apply le_trans _ (Nat.mul_le_mul_left _ p.le)
    rw [common,←pow_add,lower];exact Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨?_,?_,?_,?_⟩
  · have h := Nat.two_pow_pos (97*height n/100-1)
    unfold N lower
    conv_rhs => rw [show 97*height n/100=97*height n/100-1+1 by omega,pow_succ]
    omega
  · rw [num,←pow_succ,common];exact Nat.pow_lt_pow_right (by decide) (by omega)
  · apply le_trans _ (Nat.mul_le_mul_right _ p.le)
    rw [later,lower,←pow_add,←pow_succ',←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  calc
    _ ≤ 4*(2^bits n*(common n*v+common n*v)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.add_le_add_left e _))
    _ = v*2^(bits n+939*height n/1000+3) := by unfold common;rw [pow_add,pow_add];ring
    _ < v*lower n^2 := by
      apply Nat.mul_lt_mul_of_pos_left _ ((Nat.two_pow_pos _).trans p)
      rw [lower,←pow_mul]
      exact Nat.pow_lt_pow_right (by decide) (by omega)

def bank (f : ℕ → Sample n) (V : Finset ℕ) (i : ℕ) :=
  live V (fun x => words (F f x)) (later n) i
theorem pair (a : 2^128≤n) {f : ℕ → Sample n} {pol : Policy n}
    (o : Ordered (count n) (Done pol) f) :
    ∃ V⊆range (count n), (∀ i∈V,∀ k∈V,key (F f i)=key (F f k)) ∧
    ∃ i∈V, ∃ j∈V, i<j ∧ common n<(bank f V i ∩ bank f V j).card := by
  have d (i) (u : i<count n) : real (F f i) := peerReal (o.1 i u).1.1
  obtain ⟨V,s,b,c⟩ := StripPoolDense.extract a d
  obtain ⟨l,_,h,e⟩ := budget a b
  have t (i) (u : i∈V) := supply a (d i (mem_range.mp (s u)))
  obtain ⟨i,u,j,v,z,w⟩ := overlap V (range (2^bits n)) (fun i => words (F f i)) (lower n)
    (common n) (later n) (fun i u => ⟨(t i u).1,l.trans (t i u).2⟩)
    (by rw [card_range];exact h) (by rw [card_range];exact e)
  refine ⟨V,s,c,?_⟩
  rcases lt_or_gt_of_ne z with y|y
  · exact ⟨i,u,j,v,y,w⟩
  exact ⟨j,v,i,u,y,by rw [inter_comm];exact w⟩
#print axioms budget
#print axioms pair
end
end StripPoolFrequent
