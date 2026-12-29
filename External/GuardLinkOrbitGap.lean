-- Lean 4.30.0-rc2. Conditional full depth and unconditional slack at full depth.
import GuardLinkOrbitRange
namespace GuardLinkOrbitGap
open Classical GuardDualFuture ForestGateFamily StripPoolPhase StripPoolCharge StripPoolAfter
open GuardLinkOrbitReturn GuardLinkTopWindow GuardLinkOrbitRange
variable {n d : ℕ}
theorem weight (a : 2^128≤n) (h : d≤depth n) : d^1990<K n := by
  have f : d≤2^speed n := h.trans (Nat.div_le_self _ _)
  apply (Nat.pow_le_pow_left f 1990).trans_lt
  rw [←pow_mul]
  unfold K speed StripPreSpan.g
  have := (StripPoolRates.room a).1
  exact Nat.pow_lt_pow_right (by decide) (by omega)

def Extreme (d : ℕ) := ∃ e : ℕ,e≤2*d+1 ∧ Close (d^1990) (3^d) (2^e)
theorem collapse (a : 2^128≤n) (h : length n<depth n+1) :
    ∃ d, d=length n ∧ 627*height n/1000<d ∧ d≤depth n ∧ Extreme d := by
  refine ⟨length n,rfl,size a,by omega,?_⟩
  have v : Returns n (length n) := by
    unfold length GuardLinkOrbitReturn.first at *
    split at h
    · rename_i t
      rw [dif_pos t,min_eq_right (by omega : Nat.find t≤depth n+1)]
      exact Nat.find_spec t
    omega
  obtain ⟨_,e,b,c⟩ := v
  have p := weight a (show length n≤depth n by omega)
  refine ⟨e,b,?_,?_⟩
  · rcases le_total (3^length n) (2^e) with f|f
    · exact (Nat.mul_le_mul_left _ f).trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
    linarith only [c.1,
      Nat.mul_le_mul_left (K n-length n^1990) f,
      congrArg (fun y => y*3^length n) (Nat.sub_add_cancel p.le),
      congrArg (fun y => y*2^e) (Nat.sub_add_cancel p.le)]
  rcases le_total (2^e) (3^length n) with f|f
  · exact (Nat.mul_le_mul_left _ f).trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
  linarith only [c.2,Nat.mul_le_mul_left (K n-length n^1990) f,
    congrArg (fun y => y*3^length n) (Nat.sub_add_cancel p.le),
    congrArg (fun y => y*2^e) (Nat.sub_add_cancel p.le)]

theorem full (a : 2^128≤n) (h : ∀ d,627*height n/1000<d → d≤depth n → ¬Extreme d) :
    length n=depth n+1 := by
  apply le_antisymm (min_le_left _ _)
  by_contra! v
  obtain ⟨d,_,s,t,w⟩ := collapse a v
  exact h d s t w

def cap (n : ℕ) := K n/(depth n+1)
theorem slack (a : 2^128≤n) :
    (2^(87*height n/100)+1)*2^(249*height n/2000)≤cap n ∧
    cap n≤2^(1989*height n/2000+10) := by
  have H := (StripPoolRates.room a).1
  have d : depth n=2^(speed n-3) := by
    unfold depth horizon
    rw [show speed n=speed n-3+3 by unfold speed;omega,pow_add]
    rw [show (8:ℕ)=2^3 by decide,Nat.mul_div_cancel _ (by decide : 0<2^3)]
    rw [Nat.add_sub_cancel]
  constructor
  · rw [cap,Nat.le_div_iff_mul_le (by omega : 0<depth n+1)]
    have add (x : ℕ) : 2^x+1≤2^(x+1) := by rw [pow_succ];have := Nat.two_pow_pos x;omega
    rw [d]
    apply (Nat.mul_le_mul (Nat.mul_le_mul_right _ (add _)) (add _)).trans
    rw [←pow_add,←pow_add]
    unfold K speed StripPreSpan.g
    exact Nat.pow_le_pow_right (by decide) (by omega)
  unfold cap
  apply Nat.div_le_of_le_mul
  apply le_trans _ (Nat.mul_le_mul_right _ (Nat.le_succ _))
  rw [d,←pow_add]
  unfold K speed StripPreSpan.g
  exact Nat.pow_le_pow_right (by decide) (by omega)
#print axioms full
#print axioms slack
end GuardLinkOrbitGap
