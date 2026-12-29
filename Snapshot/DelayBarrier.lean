-- Lean 4.19.0. SharedTrace, GatePacking.union, ExitDeadline.falling, MobileSuffix.band.
import SharedTrace
import GatePacking
import ExitDeadline
import MobileSuffix
namespace DelayBarrier
open FloorUnion FloorBand FloorVisits MobileTail PrimitiveRoots CrossScale Clock24
open OddCharge WordCover SharedTrace ChargeLanding FoldShell Classical

def Thin (J k z : Nat) := ∃ b≤k, J≤b ∧ odds z (9*b)≤4*b

theorem slice (l b : Nat) (g : 9*b≤l) :
    20^b*tally (fun z => odds z (9*b)≤4*b) (2^l) ≤ 19^b*2^l := by
  have a (q r : Nat) :
      20^b*sum (fun z => bit (odds z (9*b)≤4*b)) r (q*2^(9*b)) ≤
      19^b*(q*2^(9*b)) := by
    induction q with
    | zero => simp [sum,bill]
    | succ q ih =>
      rw [Nat.succ_mul q,join,Nat.mul_add,Nat.mul_add]
      exact Nat.add_le_add ih (ReachSupport.ninths _ _ _ (.inl fun _ h => h))
  simpa only [← Nat.pow_add,Nat.sub_add_cancel g,sum,Nat.zero_add,tally] using a (2^(l-9*b)) 0

theorem relax {J b v w : Nat} (h : J≤b) (e : 20^b*v≤19^b*w) :
    20^J*v≤19^J*w := by
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.pow_add,Nat.pow_add,Nat.mul_right_comm,Nat.mul_right_comm (19^J)] at e
  exact Nat.le_of_mul_le_mul_right
    (Nat.le_trans e (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide : 19≤20) c)))
    (Nat.pow_pos (by decide))

theorem thin (l J k : Nat) (g : 9*k≤l) :
    20^J*tally (Thin J k) (2^l) ≤ (19^J*2^l)*(k+1) := by
  let P := fun b z => J≤b ∧ odds z (9*b)≤4*b
  have e : tally (Thin J k) (2^l) ≤ (19^J*2^l/20^J)*(k+1) := by
    apply GatePacking.union _ P
    · rintro z _ ⟨b,p,h⟩;exact ⟨b,by omega,h⟩
    · intro b p
      by_cases u : J≤b
      · apply (Nat.le_div_iff_mul_le (by exact Nat.pow_pos (by decide))).mpr
        rw [Nat.mul_comm]
        simpa only [P,u,true_and] using relax u (slice l b (by omega))
      · simp [P,u,tally,bit,Competition.empty]
  apply Nat.le_trans (Nat.mul_le_mul_left _ e)
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.mul_div_le _ _)

theorem safe {z h J k i : Nat} (margin : 3*J≤k) (lo : 2^(h+3*k+9)≤z) (p : ¬Thin J k z)
    (g : i≤9*k) : 2^h≤run z i := by
  let b := i/9
  have e : b≤k := by unfold b;omega
  have q : i+h≤6*(odds z i/4)+(h+3*k+9) := by
    by_cases a : J≤b
    · have f : 4*b<odds z (9*b) := Nat.lt_of_not_ge fun r => p ⟨b,e,a,r⟩
      have r := splitOdds z (9*b) (i-9*b)
      rw [Nat.add_sub_of_le (by unfold b;omega)] at r
      unfold b at *
      omega
    · unfold b at *;omega
  apply Nat.le_of_mul_le_mul_left _ (show 0<2^i from Nat.pow_pos (by decide))
  rw [← Nat.pow_add]
  apply Nat.le_trans (Nat.pow_le_pow_right (by decide) q)
  rw [Nat.pow_add,Nat.pow_mul]
  apply Nat.le_trans _ (ordered z i)
  apply Nat.mul_le_mul _ lo
  apply Nat.le_trans (Nat.pow_le_pow_left (by decide : 2^6≤3^4) _)
  rw [← Nat.pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

def Weak (j n N J k i : Nat) := ∃ z, Arrive (2^j) n N z i ∧ Thin J k z

theorem weak (j n N W J k : Nat) (g : 9*k≤j+1) (cap : 2*n≤2^j)
    (size : n*(2*N)<2^j*W) :
    20^J*tally (Weak j n N J k) N ≤ 2*W*(n+1)*((19^J*2^(j+1))*(k+1)) := by
  have a : tally (Weak j n N J k) N ≤ 2*W*(n+1)*tally (Thin J k) (2^(j+1)) := by
    apply sumCover _ _ (Arrive (2^j) n N)
    · rintro i _ ⟨z,⟨t,r,p⟩,f⟩
      have := p.2.1
      have : 0<2^j := Nat.pow_pos (by decide)
      exact ⟨z,by rw [Nat.pow_succ];omega,f,t,r,p⟩
    · exact fun _ _ _ => perTarget _ _ _ _ _ cap size
  apply Nat.le_trans (Nat.mul_le_mul_left _ a)
  rw [Nat.mul_left_comm]
  exact Nat.mul_le_mul_left _ (thin _ _ _ g)

def Delayed (j n N k M : Nat) (U : Nat → Nat) (i : Nat) :=
  ∃ z r, r≤n ∧ Landing (2^j) (N+i) z r ∧ ∃ s≤r+9*k, Trace M U (run (N+i) s)

theorem reduce {j n N J k M h i T : Nat} {U : Nat → Nat}
    (large : 2^j<N) (margin : 3*J≤k) (gap : h+3*k+10≤j)
    (e : Delayed j n N k M U i) (ok : ¬Weak j n N J k i)
    (low : ¬ExitDeadline.Late N T h i) : Captured (2^h-1) T N M U i := by
  obtain ⟨z,r,p,a,s,v,f⟩ := e
  have high := (MobileSuffix.band (y:=N+i) (j:=j) ⟨by omega,a⟩).2
  have b : 2^(h+3*k+9)≤z := by
    have u := Nat.pow_le_pow_right (by decide : 0<2) gap
    rw [show h+3*k+10=h+3*k+9+1 by omega,Nat.pow_succ] at u
    omega
  have c : ¬Thin J k z := fun q => ok ⟨z,⟨r,p,a⟩,q⟩
  have ex : ∃ t, t≤T ∧ run (N+i) t<2^h := by
    apply Classical.byContradiction
    intro no
    exact low (fun t g => Nat.le_of_not_lt fun d => no ⟨t,g,d⟩)
  obtain ⟨t,⟨g,d⟩,o⟩ := least ex
  have x : 2^h≤2^j := Nat.pow_le_pow_right (by decide) (by omega)
  have y : r≤t := Nat.le_of_not_lt fun l => by have := a.2.2 t l;omega
  have w : r+9*k<t := by
    apply Nat.lt_of_not_ge
    intro l
    have m := safe margin b c (i:=t-r) (by omega)
    rw [← a.1,← shifted,Nat.add_sub_of_le y] at m
    omega
  refine ⟨_,t,g,⟨rfl,by omega,?_⟩,s,by omega,f⟩
  intro u l
  have := o u
  omega

theorem batch (j n N W J k M h T V : Nat) (U : Nat → Nat)
    (large : 2^j<N) (margin : 3*J≤k) (gap : h+3*k+10≤j)
    (g : 9*k≤j+1) (cap : 2*n≤2^j) (size : n*(2*N)<2^j*W)
    (deep : 9*J≤h) (cap2 : 2*T≤2^h-1) (size2 : T*(2*N)<(2^h-1)*V) :
    20^J*tally (Delayed j n N k M U) N ≤
      2*W*(n+1)*((19^J*2^(j+1))*(k+1)) +
      2*V*(T+1)*(22*(19^J*2^h)+20^J*(9*J*M)) +
      20^J*tally (ExitDeadline.Late N T h) N := by
  have a : tally (Delayed j n N k M U) N ≤ tally (Weak j n N J k) N +
      tally (Captured (2^h-1) T N M U) N + tally (ExitDeadline.Late N T h) N := by
    unfold tally
    rw [← TripleAverage.add,← TripleAverage.add]
    apply HubVariance.mono
    intro i _
    by_cases p : Delayed j n N k M U i
    · rw [bit,if_pos p]
      by_cases q : Weak j n N J k i
      · simp [bit,q];omega
      by_cases r : ExitDeadline.Late N T h i
      · simp [bit,r]
      · simp [bit,q,r,reduce (T:=T) large margin gap p q r]
    · simp [bit,p]
  apply Nat.le_trans (Nat.mul_le_mul_left _ a)
  rw [Nat.mul_add,Nat.mul_add]
  have v : 0<2^h := Nat.pow_pos (by decide)
  exact Nat.add_le_add (Nat.add_le_add (weak _ _ _ _ _ _ g cap size)
    (total _ _ _ _ _ _ _ _ cap2 size2 (by omega) deep)) (Nat.le_refl _)
#print axioms safe
#print axioms reduce
#print axioms batch
end DelayBarrier
