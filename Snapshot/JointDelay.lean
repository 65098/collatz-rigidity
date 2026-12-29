-- Lean 4.19.0. Requires DelayChain, MobileTail and MobileSuffix.
import DelayChain
namespace JointDelay
open DelayChain DelayBarrier MobileTail MobileSuffix PrimitiveRoots PrimitiveTail
open GatePacking CrossScale Clock24 FloorVisits FloorUnion OddCharge WordCover Classical
open ChargeLanding FloorRoot

-- Exceptional sources are independent of the root and of all lists.
def Loss (D h J k T i : Nat) :=
  ∃ j<D, h≤j ∧ (Weak j T (2^D) J k i ∨ BadCut (2^j) T (2^D) (j+1) J i)

def billAt (D J k T : Nat) :=
  2*(4*T+1)*(T+1)*((k+1+22*(9*J+1))*(19^J*2^(D+1)))

theorem total (D h J k T : Nat) (lo : 1≤h) (cap : 2*T≤2^h)
    (depth : 9*k≤h) (margin : 3*J≤k) :
    20^J*tally (Loss D h J k T) (2^D) ≤ billAt D J k T*D := by
  let R := fun j i => h≤j ∧ (Weak j T (2^D) J k i ∨ BadCut (2^j) T (2^D) (j+1) J i)
  have a : tally (Loss D h J k T) (2^D) ≤ billAt D J k T/20^J*D := by
    apply GatePacking.union _ R
    · exact fun _ _ p => p
    intro j l
    by_cases u : h≤j
    · let W := (4*T+1)*2^(D-j)
      have size : T*(2*2^D)<2^j*W := Nat.lt_of_lt_of_le
        (ExitDeadline.width (by omega : j≤D) (by omega : 1≤j)) (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
      have c := Nat.le_trans cap (Nat.pow_le_pow_right (by decide) u)
      have e : 2^j<2^(j+1) := by
        rw [Nat.pow_succ];have : 0<2^j := Nat.pow_pos (by decide);omega
      have b := DelayBarrier.weak j T (2^D) W J k (by omega) c size
      have d := MobileTail.transfer _ _ _ _ _ J c size e (by omega)
      have v : tally (R j) (2^D) ≤ tally (Weak j T (2^D) J k) (2^D) +
          tally (BadCut (2^j) T (2^D) (j+1) J) (2^D) := by
        unfold tally
        rw [← TripleAverage.add]
        apply HubVariance.mono
        intro i _
        by_cases p : Weak j T (2^D) J k i <;> simp [R,bit,u,p]
      apply (Nat.le_div_iff_mul_le (by exact Nat.pow_pos (by decide))).mpr
      rw [Nat.mul_comm]
      apply Nat.le_trans (Nat.mul_le_mul_left _ v)
      rw [Nat.mul_add]
      apply Nat.le_trans (Nat.add_le_add b d)
      unfold billAt W
      rw [show 2^(D+1)=2^(D-j)*2^(j+1) by rw [← Nat.pow_add,show D-j+(j+1)=D+1 by omega],
        Nat.add_mul (k+1),Nat.mul_add (2*(4*T+1)*(T+1))]
      exact Nat.le_of_eq (by ac_rfl)
    · simp [R,u,tally,bit,Competition.empty]
  apply Nat.le_trans (Nat.mul_le_mul_left _ a)
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.mul_div_le _ _)

-- A single good source has bounds for every pair of levels and every shorter block.
theorem joint {D h J k T i j b z v r t p : Nat}
    (ok : ¬Loss D h J k T i) (hi : j<D) (low : h≤b)
    (m : 3*J≤p) (n : p≤k) (gap : b+3*p+11≤j)
    (a : Landing (2^j) (2^D+i) z r) (q : Landing (2^b) (2^D+i) v t) (time : t≤T) :
    r+9*p<t ∧ odds (2^D+i) r+4*p<odds (2^D+i) t ∧
      (∀ y≤z, ∀ s, run y s=z → s<9*J ∧ v<y) ∧
      (∀ y≤v, ∀ s, run y s=v → s<9*J) := by
  have large : 2^j<2^D := by
    have y := Nat.pow_le_pow_right (by decide : 0<2) (show j+1≤D by omega)
    rw [Nat.pow_succ] at y
    have : 0<2^j := Nat.pow_pos (by decide)
    omega
  have l : r≤t := by
    apply Nat.le_of_not_gt
    intro u
    have e := a.2.2 t u
    rw [q.1] at e
    exact Nat.not_lt_of_ge (Nat.le_trans q.2.1 (Nat.pow_le_pow_right (by decide) (by omega))) e
  have f : ¬Weak j T (2^D) J p i := by
    rintro ⟨w,c,s,d,u,e⟩
    exact ok ⟨j,hi,by omega,.inl ⟨w,c,s,by omega,u,e⟩⟩
  have d := delay a q (by omega : r≤T) large gap m f
  have o : 4*p<odds z (9*p) := Nat.lt_of_not_ge fun u =>
    f ⟨z,⟨r,by omega,a⟩,p,by omega,by omega,u⟩
  have e := splitOdds (2^D+i) r (t-r)
  rw [Nat.add_sub_of_le l,a.1] at e
  have c := splitOdds z (9*p) (t-r-9*p)
  rw [Nat.add_sub_of_le (by omega)] at c
  have small {u x y s w : Nat} (g : h≤u) (b : u<D) (p : Landing (2^u) (2^D+i) x w)
      (t0 : w≤T) (a : y≤x) (e : run y s=x) : s<9*J := by
    have L : y<2^(u+1) := by
      have := p.2.1
      have : 0<2^u := Nat.pow_pos (by decide)
      rw [Nat.pow_succ];omega
    exact Nat.lt_of_not_ge fun r => ok ⟨u,b,g,.inr ⟨x,⟨w,t0,p⟩,y,L,s,r,e⟩⟩
  refine ⟨d,by omega,?_,fun y w s u => small low (by omega) q time w u⟩
  intro y w s u
  have z0 := small (by omega) hi a (by omega) w u
  refine ⟨z0,?_⟩
  have y0 := rise y s
  rw [u] at y0
  have L := (band (y:=2^D+i) (j:=j) ⟨by omega,a⟩).2
  apply Nat.lt_of_not_ge
  intro h0
  have E := Nat.le_trans y0 (Nat.mul_le_mul_left _ (Nat.le_trans h0 q.2.1))
  rw [← Nat.pow_add] at E
  have F := Nat.pow_le_pow_right (by decide : 0<2) (show s+b+1≤j by omega)
  rw [Nat.pow_succ] at F
  omega
#print axioms total
#print axioms joint
end JointDelay
