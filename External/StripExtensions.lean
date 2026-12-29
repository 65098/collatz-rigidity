-- Lean 4.30.0-rc2. Actual finite extensions from a pair of prescribed prefixes.
import StripLockGap
namespace StripExtensions
open IslandRestart Clock24 CrossScale ChargeLanding StripPull GuardClockTail Classical
noncomputable section

def Start (D i g x X : ℕ) : Prop :=
  First D x i ∧ (∀ u≤ i, ¬Hit D X u) ∧ odds X i=odds x i+g

def Full (D i g x X : ℕ) : Prop :=
  Start D i g x X ∧
  (∀ t≤16*g, 8*odds x (i+t)+7*g≤8*odds X (i+t) ∧
    8*odds X (i+t)≤8*odds x (i+t)+9*g) ∧
  ∃ d b, d≤16*g ∧ 7*g≤d+5 ∧ d≤9*g+5 ∧
    Link D i d (odds x i) b x X (run x i) (run X (i+d)) ∧
    8*odds (run x i) d+7*g≤8*b ∧
    (∀ Y, odds Y d=b → intercept d b (run x i) (run X (i+d)) ≠ offset Y d)

theorem lifts {D i g x X : ℕ} (q : Start D i g x X) (t : ℕ) :
    Start D i g (x+2^i*t) (X+2^i*t) := by
  have eq (z j : ℕ) (l : j≤ i) : odds (z+2^i*t) j=odds z j := by
    rw [show 2^i*t=2^j*(2^(i-j)*t) by rw [← mul_assoc,← pow_add,Nat.add_sub_of_le l]]
    exact (DeepFork.shadow _ _ _).1
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · unfold Hit;rw [eq x i le_rfl];exact q.1.1
  · intro j l;unfold Hit;rw [eq x j l.le];exact q.1.2 j l
  · intro j l;unfold Hit;rw [eq X j l];exact q.2.1 j l
  · rw [eq x i le_rfl,eq X i le_rfl,q.2.2]

theorem noOffset {d b y z : ℕ} (r : odds y d < b) (Y : ℕ) (m : odds Y d=b) :
    intercept d b y z ≠ offset Y d := by
  intro e
  have a : (2:ℤ)^d*z+3^b*Y = 2^d*run Y d+3^b*y := by
    unfold intercept at e
    linarith only [e,affine (y:=run Y d) rfl m]
  have c : StripIntercept.sameLine d b y z Y (run Y d) := by
    unfold StripIntercept.sameLine
    exact_mod_cast a
  exact r.ne ((StripSigned.signResidue c).trans m)

theorem upper {D i d x X b : ℕ} (l : First D x i) (r : First D X (i+d))
    (o : odds X (i+d)=odds x i+b) : 5*d≤8*b+5 := by
  have a := IslandLadder.before r
  rw [pow_add,o,pow_add] at a
  have p : 2^d≤2*3^b := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<3^odds x i*2^D)
    refine (Nat.mul_le_mul_right _ l.1).trans (a.trans_eq ?_)
    ring
  have v := Nat.pow_le_pow_left p 5
  rw [mul_pow,← pow_mul,← pow_mul,mul_comm b,pow_mul 3] at v
  have e := v.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide : 3^5≤2^8) b))
  rw [← pow_mul,← pow_add] at e
  have := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp e
  omega

theorem full {D i g x X : ℕ} (p : 0<g) (q : Start D i g x X)
    (u : ¬breach (16*g) (run x i) (16*g))
    (v : ¬breach (16*g) (run X i) (16*g)) : Full D i g x X := by
  have s (t : ℕ) (l : t≤16*g) :
      8*odds x (i+t)+7*g≤8*odds X (i+t) ∧ 8*odds X (i+t)≤8*odds x (i+t)+9*g := by
    have r : ¬(t+16*g/128<2*odds (run x i) t ∨ 2*odds (run x i) t+16*g/128<t) :=
      fun h => u ⟨t,l,h⟩
    have w : ¬(t+16*g/128<2*odds (run X i) t ∨ 2*odds (run X i) t+16*g/128<t) :=
      fun h => v ⟨t,l,h⟩
    rw [splitOdds,splitOdds X,q.2.2];omega
  refine ⟨q,s,?_⟩
  have endHit : Hit D X (i+16*g) := by
    have w : odds (run X i) (16*g)≤9*g := by
      by_contra! n
      exact v ⟨16*g,le_rfl,.inl (by omega)⟩
    have e : 3^(g+odds (run X i) (16*g))≤2^(16*g) := by
      apply (Nat.pow_le_pow_right (by decide : 0<3)
        (show g+odds (run X i) (16*g)≤10*g by omega)).trans
      rw [pow_mul,pow_mul]
      exact Nat.pow_le_pow_left (by decide : 3^10≤2^16) g
    unfold Hit
    rw [splitOdds,q.2.2,add_assoc,pow_add,mul_right_comm,pow_add 2]
    exact Nat.mul_le_mul q.1.1 e
  have a : ∃ j, Hit D X j := ⟨_,endHit⟩
  have f : First D X (Nat.find a) := ⟨Nat.find_spec a,fun _ h => Nat.find_min a h⟩
  have m := Nat.find_min' a endHit
  have w : i < Nat.find a := by by_contra! z;exact q.2.1 _ z f.1
  let d := Nat.find a-i
  have l : d≤16*g := by unfold d;omega
  have e : First D X (i+d) := by rw [show i+d=Nat.find a by unfold d;omega];exact f
  let b := g+odds (run X i) d
  have o : odds X (i+d)=odds x i+b := by rw [splitOdds,q.2.2,add_assoc]
  have n := (StripLockGap.order q.1 e (by omega)).2
  have z := upper q.1 e o
  have t : ¬(d+16*g/128<2*odds (run X i) d ∨ 2*odds (run X i) d+16*g/128<d) :=
    fun h => v ⟨d,l,h⟩
  have h := (s d l).1
  rw [o,splitOdds] at h
  refine ⟨d,b,l,?_,?_,⟨q.1,e,rfl,rfl,rfl,o⟩,by omega,noOffset (by omega)⟩ <;>
    unfold b at * <;> omega
#print axioms lifts
#print axioms full
end
end StripExtensions
