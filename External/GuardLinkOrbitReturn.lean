-- Lean 4.30.0-rc2. The first dyadic return is independent of the endpoint.
import ForestOrbitWords
namespace GuardLinkOrbitReturn
open GuardDualFuture ForestGateFamily StripPoolAfter StripPoolPhase StripPoolCharge
open GuardLinkTopWindow
open Classical
noncomputable section
variable {n p q l m z b : ℕ}
def Returns (n d : ℕ) := 0<d ∧ ∃ e : ℕ,e≤2*d+1 ∧ Close (K n) (3^d) (2^e)
def first (n : ℕ) := if h : ∃ d, Returns n d then Nat.find h else depth n+1

theorem lower (a : 2^128≤n) {d : ℕ} (r : Returns n d) :
    K n≤3^d ∧ 627*height n/1000<d := by
  obtain ⟨h,e,_,c⟩ := r
  have w : K n≤3^d := by
    by_contra! u
    exact h.ne' (StripPoolDepth.lock (l:=0) u (by simpa using c)).1
  refine ⟨w,?_⟩
  have H := (StripPoolRates.room a).1
  have g : 3^d≤2^(65*(d/41+1)) := by
    apply (Nat.pow_le_pow_right (by decide : 0<3) (by omega : d≤41*(d/41+1))).trans
    rw [pow_mul,pow_mul]; exact Nat.pow_le_pow_left (by decide) _
  have t := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (w.trans g)
  unfold StripPreSpan.g at t
  omega

theorem reduce (a : 2^128≤n) (h : 0<z) (u : q<p)
    (c : Close (K n) (2^l*(3^p*z)) (2^m*(3^q*z))) : Returns n (p-q) := by
  rw [show 2^l*(3^p*z)=z*3^q*(3^(p-q)*2^l) by
        have E : 3^(p-q)*3^q=3^p := by rw [←pow_add,Nat.sub_add_cancel u.le]
        rw [←E];ring,
      show 2^m*(3^q*z)=z*3^q*2^m by ring] at c
  have t := StripPoolScale.cancel (by positivity : 0<z*3^q) c
  have k : 1<K n := by
    have := (StripPoolRates.room a).1
    exact Nat.one_lt_two_pow (by unfold StripPreSpan.g;omega)
  have v : l≤m := by
    by_contra! w
    have f : 2^m*2≤2^l := Nat.pow_le_pow_right (by decide : 0<2) w
    have b := f.trans (Nat.le_mul_of_pos_left _ (show 0<3^(p-q) by positivity))
    linarith only [Nat.mul_le_mul_left (K n) b,t.1,Nat.mul_lt_mul_of_pos_right k (Nat.two_pow_pos m)]
  rw [show 2^m=2^l*2^(m-l) by rw [←pow_add,Nat.add_sub_of_le v],mul_comm (3^(p-q))] at t
  have s := StripPoolScale.cancel (Nat.two_pow_pos l) t
  refine ⟨by omega,m-l,?_,s⟩
  apply (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
  have g : 3^(p-q)≤2^(2*(p-q)) := by rw [pow_mul];exact Nat.pow_le_pow_left (by decide) _
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0<K n)
  rw [pow_succ]
  linarith only [s.2,Nat.mul_le_mul (show K n+1≤2*K n by omega) g]

theorem minimal {d : ℕ} (h : Returns n d) : first n≤d := by
  rw [first,dif_pos (show ∃ j,Returns n j from ⟨d,h⟩)]
  exact Nat.find_min' _ h
theorem self (a : 2^128≤n) (h : 0<z) (u : p<first n) (v : q<first n)
    (c : Close (K n) (2^l*(3^p*z)) (2^m*(3^q*z))) : p=q := by
  rcases lt_trichotomy p q with e|e|e
  · have := minimal (reduce (l:=m) (m:=l) a h e ⟨c.2,c.1⟩);omega
  · exact e
  have := minimal (reduce a h e c);omega
#print axioms self
#print axioms lower
end
end GuardLinkOrbitReturn
