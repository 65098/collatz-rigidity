-- Lean 4.30.0-rc2. Use the same source on both sides of the boundary.
import StripGateWide
namespace StripGateDual
open StripGateClock StripGatePixel GateTest FloorVisits CrossScale Clock24
open IslandLadderMass IslandPortLowShare GuardRunStack Finset Classical
noncomputable section

def both (h : ℕ) := (Good h).filter fun x => ¬exceptional h (x+1)
theorem edgeOf {h x} (v : x∈Good h) : x ∈ edge h :=
  (mem_filter.mp (mem_filter.mp v).1).1

theorem room {h x} (v : x∈Good h) : x+1<2^(h+1) := by
  have a := mem_filter.mp (edgeOf v)
  have p := mem_range.mp a.1
  rw [← pow_succ'] at p
  apply lt_of_le_of_ne p
  intro e
  apply a.2.2.2
  rw [e]
  exact ⟨h+1,by simpa using PrimitiveRoots.halve (h+1) 1⟩

theorem criterion : (∀ x, 0<x → Converges x) ↔ Summable (scaled both) := by
  rw [StripGateClock.criterion]
  constructor
  · intro a
    apply Summable.of_nonneg_of_le (fun _ => by unfold scaled;positivity) _ a
    intro h
    exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (Nat.cast_le.mpr
      (card_le_card (filter_subset _ _))) (by positivity)) (by positivity)
  intro a
  apply Summable.of_nonneg_of_le (fun _ => by unfold scaled;positivity) _ (a.add (paid.mul_left 4))
  intro h
  let U := (range (2*2^h)).filter (exceptional h)
  have s : Good h ⊆ both h ∪ (U.image Nat.pred) := by
    intro x v
    by_cases b : exceptional h (x+1)
    · have r := room v
      rw [pow_succ'] at r
      exact mem_union_right _ (mem_image.mpr ⟨x+1,mem_filter.mpr ⟨mem_range.mpr r,b⟩,rfl⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨v,b⟩)
  have c : ((Good h).card:ℝ) ≤ (both h).card+(U.card:ℝ) := by
    exact_mod_cast (card_le_card s).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
  have u := cost (fun _ => U) h
  simp only [rate,StripLaw.count]
  rw [← mul_div_assoc]
  apply le_trans _ (add_le_add le_rfl u)
  unfold scaled
  rw [← add_div,← add_div]
  exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right c (by positivity)) (by positivity)

def twin (h b w x p r : ℕ) :=
  ∃ i j z v, Landing (2^b) x z i ∧ Landing (2^b) (x+1) v j ∧
    i≤6*h ∧ j≤6*h ∧ Converges z ∧ ¬Converges v ∧
    p=phase h w z i (odds x i) ∧ r=phase h w v j (odds (x+1) j)

theorem pair {x h b w} (s : x∈both h) (u : valid h b w) : ∃ p r, twin h b w x p r := by
  obtain ⟨f,d⟩ := mem_filter.mp s
  obtain ⟨l,g,a,c,_⟩ := u
  obtain ⟨i,z,p,r,_⟩ := work l g a c f
  have k := reaches l g a (room f) d
  let j := Nat.find k
  obtain ⟨t,m⟩ := Nat.find_spec k
  have q : Landing (2^b) (x+1) (run (x+1) j) j :=
    ⟨rfl,m,fun n y => lt_of_not_ge (fun h => Nat.find_min k y ⟨by unfold j at y;omega,h⟩)⟩
  have e := (mem_filter.mp (edgeOf f)).2.2
  refine ⟨_,_,i,j,z,_,p,q,r,t,?_,fun m => e.2 ((WordCover.reach _ j).mpr m),rfl,rfl⟩
  rw [← p.1]
  exact (WordCover.reach _ i).mp e.1

theorem pinBoth {x h b w p r} (s : x∈both h) (u : valid h b w) (t : twin h b w x p r) :
    digit h w x≤p ∧ p≤digit h w x+1 ∧ digit h w x≤r ∧ r≤digit h w x+2 := by
  obtain ⟨i,j,z,v,f,m,_,y,_,_,rfl,rfl⟩ := t
  have a := (mem_filter.mp s).1
  have b0 : w≤h+1 := by unfold valid span at u;omega
  have g := pin (entry a u f).2.2 b0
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
  have e := pin q b0
  have l := Nat.div_le_div_right (c:=2^(h+1-w)) (Nat.le_succ x)
  have k := Nat.div_le_div_right (c:=2^(h+1-w)) (Nat.add_le_add_left (Nat.two_pow_pos (h+1-w)) x)
  rw [Nat.add_div_right _ (Nat.two_pow_pos _)] at k
  change digit h w x ≤ digit h w (x+1) at l
  change digit h w (x+1) ≤ digit h w x+1 at k
  omega

#print axioms criterion
#print axioms pair
#print axioms pinBoth
end
end StripGateDual
