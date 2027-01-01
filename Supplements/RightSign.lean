import StripSigned
namespace RightSign
open StripSigned StripPull StripIntercept StripClockCost CrossScale Clock24
theorem propagate {h x X i d a b y z : ℕ} (p : 2^1024≤h)
    (r : Link (h/8) i d a b x X y z) (v : x+1=X ∨ X+1=x)
    (m : keep h (min x X)) (g : Safe h (min x X)) :
    ∀ Y Z, sameLine d b y z Y Z →
      odds Y d + K (i+d) < b ∧
      (3:ℤ)^(K (i+d)+1) ∣ (z:ℤ)-Z := by
  have e := signed p r v m g
  intro Y Z l
  refine ⟨by rwa [←signResidue l], ?_⟩
  rw [collapse l (by omega)]
  exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
#print axioms propagate
end RightSign
