-- Lean 4.19 / 4.30-rc2. DoorWindow + BasinPeak.
import DoorWindow
import BasinPeak
namespace PeakWindow
open CrossScale Clock24 FloorRoot GateTest GuardSwitch DoorClock

-- Witness clocks s after y and d after W. Include a possible wrap to z.
theorem transfer {z t m W D y s d : Nat} (p : Period z t) (_l : m<t)
    (g : Check z D) (u : y%3≠0) (e : W=run z m) (a : run y s=run W d)
    (source : s≤D) (phase : m+d≤D ∨ (t≤m+d ∧ m+d≤t+D) ∨ s+(t-(m+d))≤D ∧ m+d<t) :
    z≤y := by
  apply Nat.le_of_not_gt
  intro h
  rw [e,← shifted] at a
  rcases phase with r|⟨r,b⟩|⟨r,b⟩
  · exact g y h u _ source _ r a
  · have w : run z (m+d)=run z (m+d-t) := by
      conv => lhs;arg 2;rw [← Nat.add_sub_of_le r]
      rw [shifted,p.2.1]
    exact g y h u _ source _ (by omega : m+d-t≤D) (a.trans w)
  · exact g y h u _ r 0 (by omega)
      (by rw [shifted,a,← shifted,Nat.add_sub_of_le (by omega),p.2.1,run])

def Seen (D t m s d : Nat) :=
  s≤D ∧ (m+d≤D ∨ (t≤m+d ∧ m+d≤t+D) ∨ s+(t-(m+d))≤D ∧ m+d<t)

theorem twelve {z t m W D A k q : Nat} (p : Period z t) (l : m<t)
    (g : Check z D) (e : W=run z m) (b : A+1=2^(k+2)*q)
    (f : run A (k+2)=W) (r : W%4096=2330) (h : Seen D t m (k+12) 12) :
    4*(z+1)≤3*(A+1) := by
  obtain ⟨⟨y,v,_,o,w⟩,_⟩ := GuardTwelve.reject b (by rwa [f])
  have a : run y (k+12)=run W 12 := by rw [← f,← shifted];exact w
  have := transfer p l g o e a h.1 h.2
  omega

theorem far {z t m W D A k q : Nat} (p : Period z t) (l : m<t)
    (g : Check z D) (e : W=run z m) (b : A+1=2^(k+5)*q)
    (f : run A (k+5)=W) (r : W%16384=302 ∨ W%16384=2730)
    (h : Seen D t m (k+14) 14) :
    32*(z+1)≤3*(A+1) := by
  have x := RiseClock.climb b
  rw [f,show (3:Nat)^(k+5)=27*3^(k+2) by
        rw [show k+5=3+(k+2) by omega,Nat.pow_add],Nat.mul_assoc] at x
  have rem : (3^(k+2)*q)%2^14=7293 ∨ (3^(k+2)*q)%2^14=10417 := by omega
  have match0 : RiseGain.Match 3 14 (3^(k+2)*q) := by
    rcases rem with w|w
    · exact (RiseClock.extend RiseClock.far.1 w).symm
    · exact (RiseClock.extend RiseClock.far.2 w).symm
  obtain ⟨y,v,_,u,w⟩ := RiseGain.gain b match0 (by omega) (by decide)
  have a : run y (k+14)=run W 14 := by rw [← f,← shifted];exact w
  have := transfer p l g u e a h.1 h.2
  omega

theorem hidden {D t m s d : Nat} (l : m<t) (h : ¬Seen D t m s d) (a : s≤D) (b : d≤D) :
    D<m+d ∧ m+d<t ∧ D<s+(t-(m+d)) := by
  unfold Seen at h;omega

#print axioms twelve
#print axioms far
#print axioms hidden
end PeakWindow

namespace PeakWindow
open CrossScale Clock24 FloorRoot GateTest GuardSwitch DoorClock

theorem reconstruct {W K : Nat} (h : 3^K ∣ W+1) :
    ∃ A q, A+1=2^K*q ∧ run A K=W ∧ 3^K*q=W+1 := by
  obtain ⟨q,e⟩ := h
  have z : 0<q := by by_cases v : q=0; · simp [v] at e
                     omega
  have a : 0<2^K*q := Nat.mul_pos (Nat.pow_pos (by decide)) z
  have g : 2^K*q-1+1=2^K*q := by omega
  have := RiseClock.climb g
  exact ⟨_,q,g,by omega,e.symm⟩

theorem forceHeight {A W K q z c : Nat} (e : A+1=2^K*q)
    (h : 3^K*q=W+1) (b : c*(z+1)≤3*(A+1)) :
    3^K*(c*(z+1))≤2^K*(3*(W+1)) := by
  have s := Nat.mul_le_mul_left (3^K) b
  rw [e] at s
  rw [← h]
  exact Nat.le_trans s (Nat.le_of_eq (by ac_rfl))

theorem farSite {z t m W D k : Nat} (p : Period z t) (l : m<t)
    (g : Check z D) (e : W=run z m) (v : 3^(k+5) ∣ W+1)
    (r : W%16384=302 ∨ W%16384=2730) (h : Seen D t m (k+14) 14) :
    3^(k+5)*(32*(z+1))≤2^(k+5)*(3*(W+1)) := by
  obtain ⟨A,q,b,f,c⟩ := reconstruct v
  exact forceHeight b c (far p l g e b f r h)

theorem twelveSite {z t m W D k : Nat} (p : Period z t) (l : m<t)
    (g : Check z D) (e : W=run z m) (v : 3^(k+2) ∣ W+1)
    (r : W%4096=2330) (h : Seen D t m (k+12) 12) :
    3^(k+2)*(4*(z+1))≤2^(k+2)*(3*(W+1)) := by
  obtain ⟨A,q,b,f,c⟩ := reconstruct v
  exact forceHeight b c (twelve p l g e b f r h)
#print axioms farSite
#print axioms twelveSite
end PeakWindow

namespace PeakWindow
open CrossScale Clock24 FloorRoot GateTest GuardSwitch DoorClock

theorem lag {W z m k c j : Nat} (e : W=run z m)
    (height : 3^k*(c*(z+1))≤2^k*(3*(W+1))) (gap : 3*3^j<c*2^j) :
    k+j<m := by
  apply Nat.lt_of_not_ge
  intro h
  have y := BasinPeak.slower (b:=z) (n:=m) (D:=k+j) h
  rw [← e,Nat.pow_add,Nat.pow_add] at y
  have l := Nat.mul_le_mul_left (3*2^j) height
  have v := Nat.mul_le_mul_left 3 y
  rw [show 3*2^j*(2^k*(3*(W+1)))=3*(3*(2^k*2^j*(W+1))) by ac_rfl] at l
  have b := Nat.le_trans l (Nat.mul_le_mul_left 3 v)
  have g := Nat.mul_lt_mul_of_pos_right gap (show 0<3*3^k*(z+1) by
    exact Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (by decide))) (by omega))
  apply Nat.not_lt_of_ge b
  exact Nat.lt_of_le_of_lt (Nat.le_of_eq (by ac_rfl)) (Nat.lt_of_lt_of_le g (Nat.le_of_eq (by ac_rfl)))

theorem farLag {z t m W D k : Nat} (p : Period z t) (l : m<t)
    (g : Check z D) (e : W=run z m) (v : 3^(k+5) ∣ W+1)
    (r : W%16384=302 ∨ W%16384=2730) (h : Seen D t m (k+14) 14) :
    k+11≤m := by
  have := lag (j:=5) e (farSite p l g e v r h) (by decide)
  omega

theorem twelveLag {z t m W D k : Nat} (p : Period z t) (l : m<t)
    (g : Check z D) (e : W=run z m) (v : 3^(k+2) ∣ W+1)
    (r : W%4096=2330) (h : Seen D t m (k+12) 12) :
    k+3≤m := by
  have := lag (j:=0) e (twelveSite p l g e v r h) (by decide)
  omega
#print axioms farLag
#print axioms twelveLag
end PeakWindow
