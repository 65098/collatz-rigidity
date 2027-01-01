-- Lean 4.30.0-rc2. Joint price for REAL pairs (higher convergent landing,
-- lower nonconvergent landing), with no equality of either clock.
import StripGateBridge
namespace RightBridge
open StripGateBridge
open StripGateClock StripGatePixel StripGateDual StripGateOverlap
open ForestGateFamily ForestGateUniversal ForestLiveRate GateTest FloorVisits
open CrossScale Clock24 Finset Classical
noncomputable section


-- Right arm version of the node extracted in StripGateDual.pinBoth.
theorem rightNode {x h b w j v : ℕ} (s : x∈both h) (u : valid h b w)
    (m : Landing (2^b) (x+1) v j) (y : j≤6*h) :
    StripLandingCell.node h (w+1) v (odds (x+1) j) j (x+1) := by
  have a := (mem_filter.mp s).1
  have q : StripLandingCell.node h (w+1) v (odds (x+1) j) j (x+1) := by
    refine ⟨(mem_filter.mp (edgeOf a)).2.1.trans (Nat.le_succ _),room a,m.1,rfl,?_⟩
    apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos (gap h))
    rw [← mul_assoc,← pow_add]
    apply le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<2)
      (show gap h+(w+1)≤b by unfold valid span at u;omega)))
    have l := MobileOctaves.pay m 1
    rw [mul_one] at l
    exact l.trans (Nat.mul_le_mul_right _
      ((MobileTail.flat (2^b) (x+1) j).trans (y.trans (Nat.lt_log2_self (n:=6*h)).le)))
  exact q

def axis (h : ℕ) := range (6*h+1) ×ˢ ({1,2} : Finset ℕ)
def label (h w z : ℕ) (p : ℕ × ℕ) :=
  phase h w z (StripLandingCell.slot h z p.1 p.2) p.1

theorem encode {x h w j z : ℕ} (p : StripLandingCell.node h (w+1) z (odds x j) j x)
    (q : j≤6*h) : ∃ a∈axis h, label h w z a = phase h w z j (odds x j) := by
  have r := mem_range.mpr ((StripLiftRisk.oddLe x j).trans_lt (Nat.lt_succ_of_le q))
  rcases StripLandingCell.clocks p (Nat.succ_pos _) with e|e
  · exact ⟨(odds x j,1),mem_product.mpr ⟨r,by simp⟩, by simp [label,e]⟩
  · exact ⟨(odds x j,2),mem_product.mpr ⟨r,by simp⟩, by simp [label,e]⟩

def compact (n h k : ℕ) (Z : Finset (ℕ × ℕ)) :=
  (Z ×ˢ (axis h ×ˢ axis k)).image fun u =>
    (label h (precision n) u.1.1 u.2.1/2^(precision n-(h-k)),label k (precision n) u.1.2 u.2.2)

theorem cardBound (n h k) (Z) :
    (compact n h k Z).card≤Z.card*(4*(6*h+1)*(6*k+1)) := by
  apply card_image_le.trans
  simp only [axis,card_product,card_range,show ({1,2}:Finset ℕ).card=2 by decide]
  exact le_of_eq (by ring)
theorem readPair {n h k y z v} {Z : Finset (ℕ × ℕ)}
    (a : 5000≤n) (p : InBlock h n) (q : InBlock k n)
    (e : bridge n h k y z v) (r : (z,v)∈Z) :
    y∈scope h k (height n) (precision n) (compact n h k Z) := by
  obtain ⟨s,t,i,j,f,g⟩ := e
  obtain ⟨P,R,u,b,c,d,A⟩ := pair s (tune a p).1
  obtain ⟨S,T,m,w,x,o,B⟩ := pair t (tune a q).1
  have eq := ForestGatePaths.time f A.1
  have eq' := ForestGatePaths.time g B.2.1
  subst u;subst w
  have E := f.1.symm.trans A.1.1
  have E' := g.1.symm.trans B.2.1.1
  subst c;subst o
  refine mem_filter.mpr ⟨s,t,_,?_,P,R,S,T,⟨i,b,z,d,A⟩,⟨m,j,x,v,B⟩,rfl⟩

  obtain ⟨c,hc,ec⟩ := encode (entry (mem_filter.mp s).1 (tune a p).1 f).2.2 A.2.2.1
  obtain ⟨o,ho,eo⟩ := encode (rightNode t (tune a q).1 g B.2.2.2.1) B.2.2.2.1
  exact mem_image.mpr ⟨((z,v),c,o),mem_product.mpr ⟨r,mem_product.mpr ⟨hc,ho⟩⟩,by
    simp only [ec,eo,A.2.2.2.2.2.2.1,B.2.2.2.2.2.2.2]⟩

theorem count {n h k} (a : 5000≤n) (p : InBlock h n) (q : InBlock k n) (l : k<h)
    (Z : Finset (ℕ × ℕ)) :
    (caught n h k Z).card ≤ 6*(Z.card*(4*(6*h+1)*(6*k+1)))*(livePool (k-precision n)).card := by
  have t := tune a p
  have d : h-k≤precision n := (show h-k≤(n+2)^6-(n+1)^6 by have := p.2;have := q.1;omega).trans t.2.1
  apply le_trans _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 6 (cardBound n h k Z)))
  apply le_trans _ (StripGateOverlap.count l d t.1 (tune a q).1 (compact n h k Z))
  apply card_le_card
  intro y u
  obtain ⟨z,v,r,e⟩ := (mem_filter.mp u).2
  exact readPair a p q e r

#print axioms rightNode
#print axioms encode
#print axioms cardBound
#print axioms readPair
#print axioms count
end
end RightBridge
