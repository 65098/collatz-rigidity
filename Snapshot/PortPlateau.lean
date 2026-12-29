-- Lean 4.19 and 4.30.0-rc2. No density assumptions.
import PortMinimum
import BranchScale

namespace PortPlateau
open PortMinimum LastOdd StableBasin CrossScale Clock24 FloorRoot GateTest
open BranchFrame ResidueBranch SharedShell WindowCatch WordCover PrimitiveRoots
open Classical OddCharge

theorem size {a j u : Nat} (m : Min a j u) (unitA : a%3≠0) :
    u≤2^j*a := m.2.2 _ (unit unitA j) ⟨0,rfl⟩

theorem priceScale {a A j R b : Nat} (ha : price A a≤2^R) (small : b≤2^j*a) :
    price A b≤2^(R+j) := by
  rw [Nat.pow_add,Nat.mul_comm]
  apply Nat.le_trans _ (Nat.mul_le_mul_left _ ha)
  unfold price
  apply Nat.le_trans (Nat.mul_le_mul_left 600 (Nat.mul_le_mul_left A small))
  exact Nat.le_of_eq (by ac_rfl)

theorem portPrice {a A j R b : Nat} (ha : price A a≤2^R) (p : Port a j b) :
    price A b≤2^(R+j) := priceScale ha (by have := p.2.2;omega)

theorem onChain {a j k u : Nat} (m : Min a j u) (le : j≤k)
    (e : Hits (2^k*a) u) : Min a k u := by
  refine ⟨m.1,e,?_⟩
  intro v o h
  apply m.2.2 v o
  apply PortCross.forward h
  exact ⟨k-j,by rw [show 2^k*a=2^(k-j)*(2^j*a) by
    rw [← Nat.mul_assoc,← Nat.pow_add,Nat.sub_add_cancel le],PrimitiveRoots.halve]⟩

-- If the minimum is below the level, read its last odd edge going to
-- this level. It locates the exact far end of the whole remaining plateau.
theorem endpoint {a j u : Nat} (f : Free a) (m : Min a j u) (sm : u<2^j*a) :
    ∃ k b, j≤k ∧ Port a k b ∧ Base b u ∧
      (∀ i, j≤i → i≤k → Min a i u) ∧
      (∀ i v, k<i → Min a i v → u<v) := by
  obtain ⟨n,e⟩ := m.2.1
  rcases LastOdd.split m.1 e with l|⟨r,b,p,i,g,_⟩
  · have z := Nat.le_mul_of_pos_left (2^j*a) (show 0<2^n from Nat.pow_pos (by decide))
    omega
  let k := r+j
  have w : Port a k b := by
    unfold k Port
    rw [Nat.pow_add,Nat.mul_assoc]
    exact p
  have h : Hits b u := ⟨i,g⟩
  have hm (l : Nat) (lo : j≤l) (hi : l≤k) : Min a l u := by
    apply onChain m lo
    apply PortCross.forward h
    exact ⟨1+(k-l),by rw [tail w _ (by omega),Nat.sub_sub_self hi]⟩
  have jle : j≤k := by unfold k;omega
  refine ⟨k,b,jle,w,⟨h,(PortMinimum.base m).2⟩,hm,?_⟩
  intro l v gt z
  have unitA : a%3≠0 := by
    have y := GateTest.unit b (1+k) w.2.1
    rwa [hit w] at y
  obtain ⟨v',m'⟩ := existsMin unitA (k+1)
  have a1 := (exactJump f (hm k jle (Nat.le_refl _)) m').mpr (.inr ⟨b,w,h⟩)
  exact Nat.lt_of_lt_of_le a1 (PortMinimum.mono m' z gt)

theorem endpointUnique {a u k l b c : Nat} (f : Free a)
    (p : Port a k b) (q : Port a l c) (h : Base b u) (g : Base c u) :
    k=l ∧ b=c := LastOdd.disjoint f p q h.1 g.1

-- The price in the conclusion is indexed by u, not by the distant port b.
theorem via {u b A H d r B m t M : Nat} {U : Nat → Nat}
    (link : Hits b u) (lo : 10≤r) (small : price A u≤2^r) (wide : 1009*r+3≤d)
    (Bdef : B=r+10) (length : 378*(B+m)≤d+1)
    (mix : Lower H u (56*r) d A)
    (loss : 8*price A u*shell (Loss d t M U) d≤2^d) :
    2^d≤4*price A u*shell (fun x => Kept u d B m t M U x ∧ Kept b d B m t M U x) d := by
  subst B
  apply Nat.le_trans (BranchScale.keep lo small wide length mix loss)
  apply Nat.mul_le_mul_left
  unfold shell tally
  apply HubVariance.mono
  intro i _
  by_cases y : Kept u d (r+10) m t M U (2^d+i)
  · have z : Kept b d (r+10) m t M U (2^d+i) :=
      ⟨⟨PortCross.forward y.1.1 link,y.1.2⟩,y.2⟩
    simp [bit,y,z]
  · simp [bit,y]

#print axioms priceScale
#print axioms portPrice
#print axioms endpoint
#print axioms endpointUnique
#print axioms via
end PortPlateau
