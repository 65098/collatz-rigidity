import StripGateBlocks
namespace RightPhase
open StripGateClock StripGatePixel StripGateBlocks Clock24 Finset Filter Classical
noncomputable section

def phases (h w : ℕ) (Z : Finset ℕ) := keys w (Z ×ˢ Ioc h (6*h))
theorem size (h w : ℕ) (Z : Finset ℕ) : (phases h w Z).card ≤ 10*h*Z.card := by
  apply (keySize w _).trans
  rw [card_product,Nat.card_Ioc,show 6*h-h=5*h by omega]
  exact le_of_eq (by ring)

theorem capture {h b w x z t : ℕ} {Z : Finset ℕ} (p : x∈Good h) (v : valid h b w)
    (l : FloorVisits.Landing (2^b) x z t) (s : z∈Z) :
    admits b w h x (phases h w Z) := by
  obtain ⟨a,c,_⟩ := entry p v l
  exact read p v ⟨z,t,l,mem_product.mpr ⟨s,mem_Ioc.mpr ⟨a,(StripLiftRisk.oddLe x t).trans c⟩⟩⟩

theorem incidences (P : Plan) {q a M : ℕ} (e : (used P q).card ≤ M)
    (h : ∀ i∈used P q, (whereAt P q i).card ≤ a) :
    rent P q ≤ (a:ℝ)*M / ((2:ℝ)^(precision q)*(q+1)) := by
  rw [incidence]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply (sum_le_sum (g:=fun _ => (a:ℝ)) (fun i p => Nat.cast_le.mpr (h i p))).trans
  rw [sum_const,nsmul_eq_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr e) (by positivity)
#print axioms size
#print axioms capture
#print axioms incidences
end
end RightPhase
