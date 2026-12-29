-- Lean 4.30.0-rc2. Same comparison in any high source shell, separation 2^m.
import IslandPortRatioOrd
namespace IslandPortRatioLift
open IslandPortRatioOrd StripGatePixel FloorVisits GateTest CrossScale Clock24
theorem lift {B x z i : ℕ} (p : B<x) (f : Landing B x z i) (m : ℕ) :
    Landing B (2^m*x) z (m+i) ∧ odds (2^m*x) (m+i)=odds x i := by
  obtain ⟨a,b⟩ := IslandPortDigitExclusion.half x m
  refine ⟨⟨by rw [shifted,a, f.1],f.2.1,?_⟩,by rw [ChargeLanding.splitOdds,a,b,zero_add]⟩
  intro j t
  rcases lt_or_ge j m with u|u
  · have r := (IslandPortDigitExclusion.half (2^(m-j)*x) j).1
    rw [← mul_assoc,← pow_add,Nat.add_sub_of_le u.le] at r
    rw [r]
    exact p.trans_le (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le u
  rw [shifted,a]
  exact f.2.2 k (by omega)

theorem exactPhase {b w : ℕ} (m z i s : ℕ) (r : w≤b+2) :
    phase (m+(b+1)) w z (m+i) s=phase (b+1) w z i s := by
  unfold phase
  rw [show m+(b+1)+1-w=m+(b+1+1-w) by omega,pow_add,pow_add 2 m,
    mul_assoc,mul_left_comm (3^s),Nat.mul_div_mul_left _ _ (Nat.two_pow_pos _)]

theorem compare {b z w : ℕ} (a : A (2^b) z) (m : ℕ) (r : w≤b+2) :
    let h := m+(b+1)
    let x := 2^m*(4*z)
    let y := 2^m*(4*z+1)
    let v := V (2^b) z
    let j := J (2^b) z
    2^h≤x ∧ y<2^(h+1) ∧ y=x+2^m ∧
    Landing (2^b) x z (m+2) ∧ Landing (2^b) y v (m+j) ∧
    odds x (m+2)=0 ∧ odds y (m+j)=1 ∧ Converges x ∧ Converges y ∧
    phase h w z (m+2) 0≤phase h w v (m+j) 1 ∧
    phase h w v (m+j) 1≤phase h w z (m+2) 0+2 := by
  obtain ⟨f,u,g,t,c,_⟩ := real a
  have l := a.1
  have q := a.2.1
  obtain ⟨s,d⟩ := lift (by omega) f m
  obtain ⟨k,e⟩ := lift (by omega) g m
  dsimp only
  refine ⟨?_,?_,by ring,s,k,d.trans u,e.trans t,?_,?_,?_⟩
  · rw [pow_add,pow_succ]
    exact Nat.mul_le_mul_left _ (by omega)
  · rw [add_assoc,pow_add,pow_succ,pow_succ]
    exact Nat.mul_lt_mul_of_pos_left (by omega) (Nat.two_pow_pos _)
  · exact (WordCover.reach _ (m+2)).mpr (by rw [s.1];exact a.2.2.2)
  · exact (WordCover.reach _ (m+J (2^b) z)).mpr (by rw [k.1];exact c)
  rw [exactPhase _ _ _ _ r,exactPhase _ _ _ _ r]
  exact near a _ _
#print axioms compare
end IslandPortRatioLift
