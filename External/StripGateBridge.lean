-- Lean 4.30.0-rc2. Joint price for REAL pairs (higher convergent landing,
-- lower nonconvergent landing), with no equality of either clock.
import StripGateCross
namespace StripGateBridge
open StripGateClock StripGatePixel StripGateDual StripGateOverlap
open ForestGateFamily ForestGateUniversal ForestLiveRate GateTest FloorVisits
open CrossScale Clock24 Finset Classical
noncomputable section

def precision (n : ℕ) := height n-gap ((n+2)^6)-1
theorem tune {n h} (a : 5000≤n) (p : InBlock h n) :
    valid h (height n) (precision n) ∧ (n+2)^6-(n+1)^6≤precision n ∧
    height n=precision n+gap ((n+2)^6)+1 := by
  have l := Nat.pow_le_pow_left (show 100*(n+2)≤101*(n+1) by omega) 6
  rw [mul_pow,mul_pow] at l
  obtain ⟨m,t,r,v,_⟩ := ForestGatePaths.size (by omega) p.1 p.2
  have y := p.2
  have r0 := p.1
  have c := IslandPortDigitAfter.wide (m.trans p.2)
  have g : gap ((n+2)^6)≤IslandPortDigitAfter.clock ((n+2)^6) :=
    (Nat.log2_lt (by omega : 6*(n+2)^6≠0)).mpr
      ((show 6*(n+2)^6≤7*(n+2)^6 by omega).trans_lt Nat.lt_log2_self)
  have u : gap h≤gap ((n+2)^6) :=
    (Nat.log2_lt (by omega : 6*h≠0)).mpr ((Nat.mul_le_mul_left 6 p.2).trans_lt Nat.lt_log2_self)
  unfold precision valid span height
  omega

def bridge (n h k y z v : ℕ) :=
  y∈both h ∧ prefixAt y k∈both k ∧ ∃ i j,
    Landing (2^height n) y z i ∧ Landing (2^height n) (prefixAt y k+1) v j

theorem realise {n h k y} (a : 5000≤n) (p : InBlock h n) (q : InBlock k n)
    (s : y∈both h) (r : prefixAt y k∈both k) : ∃ z v, bridge n h k y z v := by
  obtain ⟨_,_,i,_,z,_,f,_⟩ := pair s (tune a p).1
  obtain ⟨_,_,_,j,_,v,_,g,_⟩ := pair r (tune a q).1
  exact ⟨z,v,s,r,i,j,f,g⟩

theorem colors {n h k y z v} (e : bridge n h k y z v) :
    z≤2^height n ∧ v≤2^height n ∧ Converges z ∧ ¬Converges v := by
  obtain ⟨s,r,i,j,f,g⟩ := e
  have C := (mem_filter.mp (edgeOf (mem_filter.mp s).1)).2.2
  have N := (mem_filter.mp (edgeOf (mem_filter.mp r).1)).2.2
  refine ⟨f.2.1,g.2.1,?_,?_⟩
  · rw [← f.1]; exact (WordCover.reach _ i).mp C.1
  rw [← g.1]
  exact fun w => N.2 ((WordCover.reach _ j).mpr w)

def table (n h k : ℕ) (Z : Finset (ℕ × ℕ)) :=
  let V := range (6*h+1)
  let w := precision n
  (Z ×ˢ ((V ×ˢ V) ×ˢ (V ×ˢ V))).image fun u =>
    (phase h w u.1.1 u.2.1.1 u.2.1.2/2^(w-(h-k)),phase k w u.1.2 u.2.2.1 u.2.2.2)
theorem size (n h k) (Z) : (table n h k Z).card≤Z.card*(6*h+1)^4 := by
  apply card_image_le.trans
  simp only [card_product,card_range]
  exact le_of_eq (by ring)
theorem read {n h k y z v} {Z : Finset (ℕ × ℕ)}
    (a : 5000≤n) (p : InBlock h n) (q : InBlock k n) (l : k<h)
    (e : bridge n h k y z v) (r : (z,v)∈Z) :
    y∈scope h k (height n) (precision n) (table n h k Z) := by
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
  let y' := prefixAt y k+1
  have o : ∀ x d, odds x d≤d := by
    intro x d
    induction d with
    | zero => exact le_rfl
    | succ d ih => rw [odds];omega
  have L := A.2.2.1
  have M := B.2.2.2.1
  refine mem_image.mpr ⟨((z,v),(i,odds y i),(j,odds y' j)),mem_product.mpr ⟨r,mem_product.mpr
    ⟨mem_product.mpr ⟨mem_range.mpr (by simp only; omega),mem_range.mpr (by simp only; have := o y i;omega)⟩,
    mem_product.mpr ⟨mem_range.mpr (by simp only; omega),mem_range.mpr (by simp only; have := o y' j;omega)⟩⟩⟩,?_⟩
  rw [A.2.2.2.2.2.2.1,B.2.2.2.2.2.2.2]

def caught (n h k : ℕ) (Z : Finset (ℕ × ℕ)) :=
  (both h).filter fun y => ∃ z v, (z,v)∈Z ∧ bridge n h k y z v

theorem count {n h k} (a : 5000≤n) (p : InBlock h n) (q : InBlock k n) (l : k<h)
    (Z : Finset (ℕ × ℕ)) :
    (caught n h k Z).card ≤ 6*(Z.card*(6*h+1)^4)*(livePool (k-precision n)).card := by
  have t := tune a p
  have d : h-k≤precision n := (show h-k≤(n+2)^6-(n+1)^6 by have := p.2;have := q.1;omega).trans t.2.1
  apply le_trans _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 6 (size n h k Z)))
  apply le_trans _ (StripGateOverlap.count l d t.1 (tune a q).1 (table n h k Z))
  apply card_le_card
  intro y u
  obtain ⟨z,v,r,e⟩ := (mem_filter.mp u).2
  exact read a p q l e r

#print axioms tune
#print axioms realise
#print axioms colors
#print axioms read
#print axioms count
end
end StripGateBridge
