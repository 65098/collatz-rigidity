import ShellSlopeCount

/-! Equal terminal values and equal terminal odd counts recover both
statistics at a common cut, leaving only its clock to group by. -/
namespace PlasmaCut
open Finset CrossScale Clock24 RecordEncode ShellPull Q1Retention
open ShellSlope (width candidate)
variable {x z L H : ℕ} {U : Finset ℕ}

def Z (H z : ℕ) := (run z H,odds z H)

theorem chooseClock (l : 0<L) (p : 0<x) (a : candidate L x z) (H : ℕ) :
    ∃ j ≤ H, RecordShort.bounded z j (width L H) ∧
      (j=H ∨ onOrbit x (run z j)) := by
  obtain ⟨o,r,i,f,e⟩ := a
  rcases le_total H (word z r).sum with w|w
  · exact ⟨H,le_rfl,fun s hs => ShellSlope.bounded l o f hs (hs.trans w),Or.inl rfl⟩
  have u := (Competition.WordClock.pathClock (path o r)).1
  rw [List.sum_reverse,e] at u
  obtain ⟨j,_,g⟩ := reach x p i
  exact ⟨_,w,fun s hs => ShellSlope.bounded l o f (hs.trans w) hs,Or.inr ⟨j,g.trans u.symm⟩⟩

theorem recoverOdd {j b : ℕ} (l : j≤H) (e : run z j=run b j)
    (v : odds z H=odds b H) : odds z j=odds b j := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [ChargeLanding.splitOdds,ChargeLanding.splitOdds b,e] at v
  exact Nat.add_right_cancel v

theorem fiber {j : ℕ} {y : ℕ × ℕ} (g : Function.Injective (run x)) (s : j≤H)
    (a : ∀ z ∈ U, RecordShort.bounded z j (width L H) ∧
      (j=H ∨ onOrbit x (run z j)) ∧ Z H z=y) :
    U.card ≤ H*width L H+1 := by
  rcases U.eq_empty_or_nonempty with h|⟨b,hb⟩
  · simp [h]
  obtain ⟨_,v,d⟩ := a b hb
  apply RecordShort.count (q:=odds b j) (y:=run b j) s
  intro z hz
  obtain ⟨r,u,e⟩ := a z hz
  have w := Prod.mk.inj (e.trans d.symm)
  have t : run z j=run b j := by
    by_cases q : j=H
    · rw [q,w.1]
    exact ShellPull.recover g s (u.resolve_left q) (v.resolve_left q) w.1
  exact ⟨r,recoverOdd s t w.2,t⟩

theorem sharp (l : 0<L) (p : 0<x) (g : Function.Injective (run x))
    (a : ∀ z ∈ U, candidate L x z) (H : ℕ) :
    U.card ≤ (H+1)*(H*width L H+1)*(U.image (Z H)).card := by
  choose! j s b d using (fun z hz => chooseClock l p (a z hz) H)
  let key := fun z => (j z,Z H z)
  let P := range (H+1) ×ˢ U.image (Z H)
  have m : Set.MapsTo key U P := fun z hz => mem_product.mpr
    ⟨mem_range.mpr (Nat.lt_succ_of_le (s z hz)),mem_image_of_mem _ hz⟩
  rw [card_eq_sum_card_fiberwise m]
  apply le_trans (b:=∑ _k ∈ P, (H*width L H+1))
  · apply sum_le_sum
    rintro ⟨r,y⟩ hk
    apply fiber (y:=y) g (Nat.le_of_lt_succ (mem_range.mp (mem_product.mp hk).1))
    intro z hz
    obtain ⟨u,w⟩ := mem_filter.mp hz
    obtain ⟨v,e⟩ := Prod.mk.inj w
    subst r
    exact ⟨b z u,d z u,e⟩
  rw [sum_const,smul_eq_mul]
  unfold P
  rw [card_product,card_range,mul_right_comm]

theorem count (l : 0<L) (p : 0<x) (g : Function.Injective (run x))
    (a : ∀ z ∈ U, candidate L x z) (H : ℕ) :
    U.card ≤ 2*(H+1)^2*(H*width L H+1)*(U.image (Z H)).card := by
  apply (sharp l p g a H).trans
  apply Nat.mul_le_mul_right
  apply Nat.mul_le_mul_right
  nlinarith

#print axioms fiber
#print axioms sharp
#print axioms count
end PlasmaCut
