-- Fixed upper gate U, moving low gate L. No assertion about weighted
-- first-landing probabilities of the exceptional low labels in this file.
import ExitPrune
namespace ExitRecord
open Clock24 CrossScale ChargeLanding FloorVisits InverseExit PrimitiveRoots WordCover
open OddCharge GateTest Classical

def rare (k y : ℕ) := 5*k≤odds y (9*k)

theorem rareCount (k d : ℕ) (l : 9*k≤d) :
    20^k*tally (rare k) (2^d)≤19^k*2^d := by
  have a (n : ℕ) : 20^k*tally (rare k) (n*2^(9*k)) ≤19^k*(n*2^(9*k)) := by
    induction n with
    | zero => simp [tally,bill]
    | succ n ih =>
      let b := n*2^(9*k)
      have w := ReachSupport.ninths k b (fun i => 5*k≤ i) (Or.inr (by simp))
      have z (m : ℕ) : tally (rare k) (b+m)=tally (rare k) b+
          bill (fun i => bit (5*k≤odds (b+i) (9*k))) m := by
        unfold tally rare
        induction m with
        | zero => rfl
        | succ m ih => rw [← Nat.add_assoc,bill,ih,bill.eq_2 _ m,Nat.add_assoc]
      rw [Nat.succ_mul,z,Nat.mul_add,Nat.mul_add]
      exact Nat.add_le_add ih w
  simpa only [← pow_add,Nat.sub_add_cancel l] using a (2^(d-9*k))

theorem fall {k y U L : ℕ} (h : 2≤k) (w : 2^(9*k)≤L) (u : U≤2*L)
    (l : y≤U) (z : ¬rare k y) : run y (9*k)≤L := by
  have b : 3^odds y (9*k) ≤ 2^(8*k) := by
    apply le_trans (Nat.pow_le_pow_right (by decide : 0<3)
      (by unfold rare at z;omega : odds y (9*k)≤5*k))
    rw [pow_mul,pow_mul];exact Nat.pow_le_pow_left (by decide) _
  obtain ⟨a,e,r⟩ := RealWindow.offset y (9*k)
  have g : a+2^(9*k) ≤ 3^odds y (9*k)*2^(9*k) := le_trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)) r
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos (9*k))
  apply le_trans (b:=3^odds y (9*k)*(y+2^(9*k)))
  · rw [mul_add,e];exact Nat.add_le_add_left (le_trans (Nat.le_add_right a _) g) _
  have f : 3≤2^k := le_trans (by decide : 3≤2^2) (Nat.pow_le_pow_right (by decide) h)
  conv => rhs; rw [show 9*k=8*k+k by omega,pow_add,mul_assoc]
  exact Nat.mul_le_mul b (le_trans (show y+2^(9*k)≤3*L by omega) (Nat.mul_le_mul_right _ f))

theorem associate {U L x y i A a k : ℕ} (p : Landing U x y i) (g : Bill L A A x a)
    (w : L≤U) (h : 2≤k) (v : 2^(9*k)≤L) (q : U≤2*L) (d : 2^(9*k)*U≤A)
    (z : ¬rare k y) (xp : 0<x) : matchAt L A y x := by
  have gg := g
  obtain ⟨b,j,t,f,e,u⟩ := g
  have m : i≤j := by
    by_contra! l
    have c := p.2.2 j l;rw [f.1] at c;have := f.2.1;omega
  have l : j≤ i+9*k := by
    by_contra! l
    have c := f.2.2 _ l;rw [shifted,p.1] at c
    exact c.not_ge (fall h v q p.2.1 z)
  have e0 : run y (j-i)=b := by rw [←p.1,← shifted,Nat.add_sub_of_le m,f.1]
  refine ⟨a,(j-i)+t,gg,by rw [shifted,e0,e.1],e.2.1,?_⟩
  intro s l' c
  by_cases t' : s<j-i
  · have up := AdjacentBand.upper y s (by rw [←p.1];exact GateTest.pos x i xp)
    have a1 := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0<2) (by omega : s≤9*k)) p.2.1
    exact c.1.not_ge (up.trans (a1.trans d))
  · apply e.2.2 (s-(j-i)) (by omega)
    rwa [← e0,← shifted,Nat.add_sub_of_le (by omega)]
#print axioms rareCount
#print axioms associate
end ExitRecord
