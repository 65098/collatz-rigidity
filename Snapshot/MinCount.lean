-- Lean 4.19 / 4.30.0-rc2. Price-free bound for all distinct minima.
import PortMinimum
import MobileTail
import Proofs.ReachSupport
import Proofs.SharedShell

namespace MinCount
open CrossScale Clock24 GateTest LastOdd FloorRoot PortMinimum PrimitiveRoots
open SharedShell FloorUnion FloorVisits OddCharge WordCover Classical

def Values (a u : Nat) := ∃ j, Min a j u
def Early (a d u : Nat) := ∃ j<2*d+1, Min a j u

-- Every unit ancestor of the target stays above its minimum until it hits.
theorem floor {a j u x n : Nat} (p : Min a j u) (unitX : x%3≠0)
    (e : run x n=2^j*a) {i : Nat} (h : i≤n) : u≤run x i :=
  p.2.2 _ (GateTest.unit x i unitX)
    ⟨n-i,by rw [←shifted,Nat.add_sub_of_le h,e]⟩

theorem noDrop {a j d u : Nat} (p : Min a j u) (high : 2*d+1≤j)
    (sm : u<2^(d+1)) : u≤run u d := by
  obtain ⟨n,e⟩ := p.2.1
  have pos : 0<a := by
    have s := GateTest.unit u n p.1
    rw [e] at s
    by_cases x : a=0
    · simp [x] at s
    · omega
  apply floor p p.1 e
  apply Nat.le_of_not_gt
  intro h
  have w := MobileTail.rise u n
  rw [e] at w
  have t : 2^n*u<2^j*a := calc
    _ < 2^n*2^(d+1) := Nat.mul_lt_mul_of_pos_left sm (Nat.pow_pos (by decide))
    _ = 2^(n+(d+1)) := (Nat.pow_add ..).symm
    _ ≤ 2^j := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ _ := Nat.le_mul_of_pos_right _ pos
  omega

theorem early (a d : Nat) : shell (Early a d) d≤2*d+1 := by
  unfold shell tally
  apply cover _ (fun j i => Min a j (2^d+i))
  · exact fun _ _ h => h
  · intro j _ i _ k _ h g
    have := PortMinimum.mono h g (Nat.le_refl _)
    have := PortMinimum.mono g h (Nat.le_refl _)
    omega

theorem tilt (a d r w v : Nat) (small : r≤d) (cap : 2*3^r≤2^d) (order : v≤w) :
    w^r*v^(d-r)*shell (Values a) d ≤ w^r*v^(d-r)*(2*d+1)+(w+v)^d := by
  let Q := fun z => r≤odds z d
  have l : shell (Values a) d ≤ shell (Early a d) d + shell Q d := by
    unfold shell tally
    rw [← TripleAverage.add]
    apply HubVariance.mono
    intro i hi
    by_cases p : Values a (2^d+i)
    · obtain ⟨j,h⟩ := p
      rcases Nat.lt_or_ge j (2*d+1) with e|e
      · have g : Early a d (2^d+i) := ⟨j,e,h⟩
        simp [bit,g];split <;> omega
      · have z : 2^d+i<2^(d+1) := by rw [Nat.pow_succ];omega
        have u := noDrop h e z
        have b := ClockResidue.blockBound (2^d+i) d 2 (by rwa [Nat.pow_succ] at z)
        have g : Q (2^d+i) := by
          apply Nat.le_of_not_gt
          intro t
          have y := Nat.pow_le_pow_right (by decide : 0<3) (Nat.le_of_lt t)
          omega
        simp [bit,g];split <;> omega
    · simp [bit,p]
  apply Nat.le_trans (Nat.mul_le_mul_left _ l)
  rw [Nat.mul_add]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (early a d))
    (ReachSupport.sourceTilt d (2^d) r w v small (fun i => r≤i) (fun _ _ e => .inr ⟨e,order⟩))

-- Cover an arbitrary interval by a rational tilt. r may be chosen after d.
theorem two (a b d r w v : Nat) (small : r≤d) (cap : 2*3^r≤2^d) (order : v≤w) :
    w^r*v^(d-r)*shell (fun x => Values a x ∨ Values b x) d ≤
      2*(w^r*v^(d-r)*(2*d+1)+(w+v)^d) := by
  have h : shell (fun x => Values a x ∨ Values b x) d ≤ shell (Values a) d + shell (Values b) d := by
    unfold shell tally
    rw [← TripleAverage.add]
    apply HubVariance.mono
    intro i _
    dsimp only
    unfold bit
    split
    next g => rcases g with g|g <;> rw [if_pos g] <;> omega
    · omega
  apply Nat.le_trans (Nat.mul_le_mul_left _ h)
  rw [Nat.mul_add,Nat.two_mul]
  exact Nat.add_le_add (tilt a d r w v small cap order) (tilt b d r w v small cap order)

#print axioms floor
#print axioms noDrop
#print axioms tilt
#print axioms two
end MinCount
