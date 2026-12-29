-- Lean 4.30.0-rc2. Requires External/BranchDensity and BranchFrameBridge.
import BranchFrameBridge
import PortPlateau

namespace PortFrameBridge
open BranchFrameBridge BranchFrame BranchDensity SharedShell PortMinimum LastOdd
open StableBasin StableEntry ResidueBranch FloorRoot WindowCatch Clock24 CrossScale
open PrimitiveRoots WordCover OddCharge Classical

-- Avoiding u also avoids every target downstream from u, with no loss in t.
theorem pushed {b u d B m t M x : Nat} {U : Nat → Nat} (link : Hits b u)
    (h : Kept u d B m t (M+1) (plus u M U) x) :
    Kept b d B m t (M+1) (plus b M U) x := by
  obtain ⟨base,f,c,no⟩ := h
  refine ⟨⟨PortCross.forward base.1 link,base.2⟩,f,c,?_⟩
  rintro ⟨s,l,i,w,q,e⟩
  by_cases z : i=M
  · subst i
    obtain ⟨j,y⟩ := link
    simp [plus] at e
    exact no ⟨s,l,M,by omega,j+q,by simp [plus,shifted u j,y,e]⟩
  · exact no ⟨s,l,i,w,q,by simpa [plus,z] using e⟩

-- a is the minimum; w may be a or an off-cycle predecessor of a.
-- The branch cost and every numerical budget use u, not b.
theorem simultaneous {a b u d H r m t M A : Nat} {U : Nat → Nat}
    (root : Minimum a) (hit : Hits a b) (link : Hits b u)
    (big : a<2^d) (long : 3*d≤t)
    (lo : 10≤r) (small : price A u≤2^r) (wide : 1009*r+3≤d)
    (fit : 378*(r+10+m)≤d+1)
    (mix : Lower H u (56*r) d A)
    (loss : 8*price A u*shell (Loss d t (M+1) (plus u M U)) d≤2^d) :
    2^d≤4*price A u*shell (fun x =>
      Branch a u (r+10) m d M U x ∧ Branch a b (r+10) m d M U x ∧
      ¬Seen x t (M+1) (plus u M U) ∧ (∀ j, run x j=u → t<j) ∧
      (∀ j, run x j=b → t<j)) d := by
  apply Nat.le_trans (BranchScale.keep lo small wide fit mix loss)
  apply Nat.mul_le_mul_left
  unfold shell tally
  apply HubVariance.mono
  intro i _
  by_cases q : Kept u d (r+10) m t (M+1) (plus u M U) (2^d+i)
  · have ax : a<2^d+i := by omega
    obtain ⟨l,_,z⟩ := BranchFrameBridge.branch root (PortCross.forward link hit) ax long q
    obtain ⟨h,_,e⟩ := BranchFrameBridge.branch root hit ax long (pushed link q)
    have no := q.2.2.2
    simp only [bit,if_pos q,if_pos (And.intro l (And.intro h (And.intro no (And.intro z e)))),Nat.le_refl]
  · simp [bit,q]

theorem plateau {a w j u d H r m t M A : Nat} {U : Nat → Nat}
    (root : Minimum a) (wa : Hits a w) (free : Free w)
    (low : Min w j u) (strict : u<2^j*w)
    (big : a<2^d) (long : 3*d≤t)
    (lo : 10≤r) (small : price A u≤2^r) (wide : 1009*r+3≤d)
    (fit : 378*(r+10+m)≤d+1)
    (mix : Lower H u (56*r) d A)
    (loss : 8*price A u*shell (Loss d t (M+1) (plus u M U)) d≤2^d) :
    ∃ k b, j≤k ∧ Port w k b ∧ Base b u ∧
      (∀ i, j ≤ i → i ≤ k → Min w i u) ∧
      (∀ i v, k < i → Min w i v → u < v) ∧
      2^d≤4*price A u*shell (fun x =>
        Branch a u (r+10) m d M U x ∧ Branch a b (r+10) m d M U x ∧
        ¬Seen x t (M+1) (plus u M U) ∧ (∀ j, run x j=u → t<j) ∧
        (∀ j, run x j=b → t<j)) d := by
  obtain ⟨k,b,g,p,y,range,jump⟩ := PortPlateau.endpoint free low strict
  have ba := PortCross.forward (show Hits w b from ⟨_,LastOdd.hit p⟩) wa
  exact ⟨k,b,g,p,y,range,jump,simultaneous root ba y.1 big long lo small wide fit mix loss⟩

#print axioms pushed
#print axioms simultaneous
#print axioms plateau
end PortFrameBridge
