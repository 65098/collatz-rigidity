import CrossScale
namespace Clock24
open CrossScale

def odds (x : Nat) : Nat → Nat
  | 0 => 0
  | j+1 => odds x j + run x j % 2

theorem left5 (q : Nat) :
    run (96*q+3) 5 = 27*q+1 ∧ odds (96*q+3) 5 = 2 := by
  have a : T (96*q+3) = 144*q+5 := by unfold T; split <;> omega
  have b : T (144*q+5) = 216*q+8 := by unfold T; split <;> omega
  have c : T (216*q+8) = 108*q+4 := by unfold T; split <;> omega
  have d : T (108*q+4) = 54*q+2 := by unfold T; split <;> omega
  have e : T (54*q+2) = 27*q+1 := by unfold T; split <;> omega
  simp only [odds,run,a,b,c,d,e]
  refine ⟨trivial, ?_⟩
  omega

theorem right5 (q : Nat) :
    run (96*q+4) 5 = 27*q+2 ∧ odds (96*q+4) 5 = 2 := by
  have a : T (96*q+4) = 48*q+2 := by unfold T; split <;> omega
  have b : T (48*q+2) = 24*q+1 := by unfold T; split <;> omega
  have c : T (24*q+1) = 36*q+2 := by unfold T; split <;> omega
  have d : T (36*q+2) = 18*q+1 := by unfold T; split <;> omega
  have e : T (18*q+1) = 27*q+2 := by unfold T; split <;> omega
  simp only [odds,run,a,b,c,d,e]
  refine ⟨trivial, ?_⟩
  omega

theorem shifted (x j t : Nat) : run x (j+t) = run (run x j) t := by
  induction t with
  | zero => rfl
  | succ t ih => exact congrArg T ih

theorem hit_orders {x y v i j r : Nat} (hv : run x r = v)
    (avoid : ∀ s, run y s ≠ v) (meet : run x i = run y j) :
    r < i ∧ run y j = run v (i-r) := by
  have h : r < i := by
    apply Classical.byContradiction
    intro h
    have a := congrArg (fun w => run w (r-i)) meet
    simp only [← shifted] at a
    rw [show i+(r-i)=r by omega, hv] at a
    exact avoid _ a.symm
  refine ⟨h, ?_⟩
  rw [← meet, ← hv, ← shifted, show r+(i-r)=i by omega]

#print axioms left5
#print axioms right5
#print axioms hit_orders
end Clock24

namespace Clock24
open CrossScale
theorem branch123 (q : Nat) :
    run (768*q+123) 8 = 729*q+118 ∧ odds (768*q+123) 8 = 5 := by
  have h0 : T (768*q+123) = 1152*q+185 := by unfold T; split <;> omega
  have h1 : T (1152*q+185) = 1728*q+278 := by unfold T; split <;> omega
  have h2 : T (1728*q+278) = 864*q+139 := by unfold T; split <;> omega
  have h3 : T (864*q+139) = 1296*q+209 := by unfold T; split <;> omega
  have h4 : T (1296*q+209) = 1944*q+314 := by unfold T; split <;> omega
  have h5 : T (1944*q+314) = 972*q+157 := by unfold T; split <;> omega
  have h6 : T (972*q+157) = 1458*q+236 := by unfold T; split <;> omega
  have h7 : T (1458*q+236) = 729*q+118 := by unfold T; split <;> omega
  simp only [odds,run,h0,h1,h2,h3,h4,h5,h6,h7]
  refine ⟨trivial, ?_⟩
  omega
#print axioms branch123
theorem branch124 (q : Nat) :
    run (768*q+124) 8 = 729*q+121 ∧ odds (768*q+124) 8 = 5 := by
  have h0 : T (768*q+124) = 384*q+62 := by unfold T; split <;> omega
  have h1 : T (384*q+62) = 192*q+31 := by unfold T; split <;> omega
  have h2 : T (192*q+31) = 288*q+47 := by unfold T; split <;> omega
  have h3 : T (288*q+47) = 432*q+71 := by unfold T; split <;> omega
  have h4 : T (432*q+71) = 648*q+107 := by unfold T; split <;> omega
  have h5 : T (648*q+107) = 972*q+161 := by unfold T; split <;> omega
  have h6 : T (972*q+161) = 1458*q+242 := by unfold T; split <;> omega
  have h7 : T (1458*q+242) = 729*q+121 := by unfold T; split <;> omega
  simp only [odds,run,h0,h1,h2,h3,h4,h5,h6,h7]
  refine ⟨trivial, ?_⟩
  omega
#print axioms branch124
theorem survives (q t : Nat) (h : t%65536=42953 ∨ t%65536=51177) :
    256*q+41 ≠ 9*t := by omega
#print axioms survives
end Clock24

namespace Clock24
open CrossScale
theorem ninth (r : Nat) :
    run (1536*r+123) 9 = 729*r+59 ∧
    run (1536*r+124) 9 = 3*(729*r+59)+5 := by
  have a := (branch123 (2*r)).1
  have b := (branch124 (2*r)).1
  rw [show 768*(2*r)+123=1536*r+123 by omega] at a
  rw [show 768*(2*r)+124=1536*r+124 by omega] at b
  change T (run _ 8) = _ ∧ T (run _ 8) = _
  rw [a,b]
  unfold T
  split <;> split <;> omega

def cut (a b : Bool) := if a = b then 0 else 1
theorem polarize (a b c d : Bool) (l : (a && c) = false) (r : (b && d) = false) :
    cut a b + cut c d = cut (a || c) (b || d) +
      2 * (if (a && d) || (b && c) then 1 else 0) := by
  revert l r
  cases a <;> cases b <;> cases c <;> cases d <;> decide
#print axioms ninth
#print axioms polarize
end Clock24
