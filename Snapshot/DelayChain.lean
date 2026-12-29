-- Lean 4.19.0. Requires DelayBarrier, GatePacking and ExitDeadline.
import DelayBarrier
namespace DelayChain
open DelayBarrier SharedTrace ExitDeadline CrossScale Clock24 FloorVisits MobileTail
open OddCharge PrimitiveRoots WordCover FloorUnion Classical

def level (h k r : Nat) := h+r*(3*k+11)
theorem step (h k r : Nat) : level h k (r+1)=level h k r+3*k+11 := by
  unfold level;rw [Nat.succ_mul];omega

def Fail (h k m N T J i : Nat) :=
  ∃ r<m, Weak (level h k (r+1)) T N J k i

theorem earlier {B A x z s : Nat} (p : Landing B x z s) (le : B≤A) :
    ∃ v r, r≤s ∧ Landing A x v r := by
  obtain ⟨r,e,f⟩ := least (P:=fun r => run x r≤A)
    ⟨s,by rw [show (fun r => run x r≤A) s=(run x s≤A) from rfl,p.1];exact Nat.le_trans p.2.1 le⟩
  exact ⟨_,r,f s (by simpa only [p.1] using Nat.le_trans p.2.1 le),rfl,e,
    fun i l => Nat.lt_of_not_ge fun t => Nat.not_le_of_gt l (f i t)⟩

theorem delay {N i j J k h T r t z y : Nat} (p : Landing (2^j) (N+i) z r)
    (q : Landing (2^h) (N+i) y t) (b : r≤T) (large : 2^j<N)
    (gap : h+3*k+11≤j) (margin : 3*J≤k) (ok : ¬Weak j T N J k i) :
    r+9*k<t := by
  have band := (MobileSuffix.band (y:=N+i) (j:=j) ⟨by omega,p⟩).2
  have lo : 2^(h+1+3*k+9)≤z := by
    have e := Nat.pow_le_pow_right (by decide : 0<2) gap
    rw [show h+3*k+11=h+1+3*k+9+1 by omega,Nat.pow_succ] at e
    omega
  have a : 2^h≤2^j := Nat.pow_le_pow_right (by decide) (by omega)
  have c : run (N+i) t≤2^h := by rw [q.1];exact q.2.1
  have d : r≤t := Nat.le_of_not_lt fun e => by have := p.2.2 t e;omega
  apply Nat.lt_of_not_ge
  intro u
  have w : ¬Thin J k z := fun e => ok ⟨z,⟨r,b,p⟩,e⟩
  have e := safe margin lo w (i:=t-r) (by omega)
  rw [← p.1,← shifted,Nat.add_sub_of_le d,Nat.pow_succ] at e
  have : 0<2^h := Nat.pow_pos (by decide)
  omega

theorem chain {N i h J k m T t z : Nat} (q : Landing (2^h) (N+i) z t)
    (b : t≤T) (large : 2^(level h k m)<N)
    (margin : 3*J≤k) (ok : ¬Fail h k m N T J i) :
    ∃ y r, Landing (2^(level h k m)) (N+i) y r ∧ r+m*(9*k+1)≤t := by
  induction m with
  | zero => exact ⟨z,t,by simpa [level] using q,by simp⟩
  | succ m ih =>
    have a : 2^(level h k m)≤2^(level h k (m+1)) :=
      Nat.pow_le_pow_right (by decide) (by rw [step];omega)
    obtain ⟨y,r,p,l⟩ := ih (Nat.lt_of_le_of_lt a large)
      (fun e => by obtain ⟨j,g,f⟩ := e;exact ok ⟨j,by omega,f⟩)
    obtain ⟨v,s,g,u⟩ := earlier p a
    have o := delay u p (by omega : s≤T) large (by rw [step];omega) margin
      (fun e => ok ⟨m,by omega,e⟩)
    exact ⟨v,s,u,by rw [Nat.succ_mul];omega⟩

def fee (D J k T : Nat) := 2*(4*T+1)*(T+1)*((19^J*2^(D+1))*(k+1))

theorem cost (D h J k m T : Nat) (g : 9*k≤h) (lo : 1≤h)
    (big : level h k m<D) (cap : 2*T≤2^h) :
    20^J*tally (Fail h k m (2^D) T J) (2^D) ≤ fee D J k T*m := by
  have a : tally (Fail h k m (2^D) T J) (2^D) ≤ fee D J k T/20^J*m := by
    apply GatePacking.union _ (fun r => Weak (level h k (r+1)) T (2^D) J k)
    · exact fun _ _ p => p
    intro r l
    let j := level h k (r+1)
    have u : h≤j := Nat.le_add_right _ _
    have v : j≤D := by
      have w := Nat.mul_le_mul_right (3*k+11) (show r+1≤m by omega)
      unfold j level at *
      omega
    have e := width (n:=T) v (by omega)
    have b := weak j T (2^D) ((4*T+1)*2^(D-j)) J k (by omega)
      (Nat.le_trans cap (Nat.pow_le_pow_right (by decide) u))
      (Nat.lt_of_lt_of_le e (Nat.mul_le_mul_right _ (Nat.sub_le _ _)))
    apply (Nat.le_div_iff_mul_le (by exact Nat.pow_pos (by decide))).mpr
    rw [Nat.mul_comm]
    apply Nat.le_trans b
    unfold fee
    rw [show 2^(D+1)=2^(D-j)*2^(j+1) by rw [← Nat.pow_add,show D-j+(j+1)=D+1 by omega]]
    exact Nat.le_of_eq (by ac_rfl)
  apply Nat.le_trans (Nat.mul_le_mul_left _ a)
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.mul_div_le _ _)
#print axioms chain
#print axioms cost
end DelayChain
