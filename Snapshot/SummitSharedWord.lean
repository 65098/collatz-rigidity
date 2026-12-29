-- Lean 4.19 / 4.30-rc2. Word certificates and a common affine constant.
import SummitBudget
import GuardSummit
namespace SummitSharedWord
open Clock24 CrossScale StableEntry FloorRoot

def Word (C d p y z : Nat) :=
  run y d=z ∧ odds y d=p ∧ 2^d*(z+1)=C+3^p*(y+1)
instance (C d p y z : Nat) : Decidable (Word C d p y z) := by unfold Word;infer_instance

def Common (d : Nat) := ∃ p y z, d≤26 ∧ p≤16 ∧ z<2^23 ∧
    Word 120455405 d p y z

theorem words : Common 26 ∧ Common 24 ∧ Common 22 := by
  exact ⟨⟨10,27105626,23851,by decide,by decide,by decide,by decide +kernel⟩,
    ⟨16,1832274,4701229,by decide,by decide,by decide,by decide +kernel⟩,
    ⟨14,3907562,4456012,by decide,by decide,by decide,by decide +kernel⟩⟩

-- Given a certificate, a deep ternary approximation forces a long initial
-- ascent on a true predecessor followed by the prescribed parity word.
theorem source {C d p y z a L : Nat} (w : Word C d p y z) (g : z≤a)
    (h : ∃ m, 2^d*(a+1)=C+3^(p+(L+1))*m) :
    ∃ u, u%3≠0 ∧ run u (L+d)=a ∧
      3^(p+L)*(u+1)+2^L*C=2^(d+L)*(a+1) := by
  obtain ⟨m,e⟩ := h
  obtain ⟨r,o,f⟩ := w
  rw [Nat.pow_add,Nat.mul_assoc (3^p)] at e
  have b : 3^p ∣ 2^d*(a-z) := by
    refine ⟨3^(L+1)*m-(y+1),?_⟩
    rw [Nat.mul_sub,Nat.mul_sub]
    have eq : 2^d*(a+1)=2^d*(z+1)+2^d*(a-z) := by
      rw [← Nat.mul_add,show z+1+(a-z)=a+1 by omega]
    rw [Nat.mul_sub] at eq;omega
  obtain ⟨q,t⟩ := SummitFlex.cancel p (a-z) d b
  have u : a=z+3^p*q := by omega
  let x := y+2^d*q
  have v : run x d=a := by unfold x;rw [(DeepFork.shadow _ _ _).2,r,o,u]
  have key : 2^d*(a+1)=C+3^p*(x+1) := by
    rw [u,show z+3^p*q+1=z+1+3^p*q by omega,Nat.mul_add,f]
    unfold x
    rw [Nat.add_right_comm y,Nat.mul_add (3^p) (y+1),← Nat.add_assoc,Nat.mul_left_comm (2^d)]
  have j : x+1=3^(L+1)*m := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0<3) (n:=p))
    (by omega)
  rw [Nat.pow_succ,Nat.mul_assoc] at j
  have mp : 0<m := by
    by_cases b : m=0
    · rw [b] at j;simp at j
    omega
  let U := 2^L*(3*m)-1
  have pos := Nat.mul_pos (Nat.two_pow_pos L) (by omega : 0<3*m)
  have l : U+1=2^L*(3*m) := by unfold U;omega
  have unit : U%3≠0 := by rw [Nat.mul_left_comm] at l;omega
  have h0 : run U L=x := by have := RiseClock.climb l;omega
  refine ⟨U,unit,by rw [shifted,h0,v],?_⟩
  rw [Nat.pow_add 2 d,Nat.mul_comm (2^d),Nat.mul_assoc (2^L),key,Nat.mul_add (2^L),
    Nat.add_comm, Nat.pow_add 3 p,l,j]
  congr 1;ac_rfl

theorem guard {C d p y z a b L : Nat} (w : Word C d p y z) (g : z≤b)
    (h : ∃ m, 2^d*(b+1)=C+3^(p+(L+1))*m)
    (r : Guard a a) (site : Hits b a) :
    3^(p+L)*(a+1)+2^L*C≤2^(d+L)*(b+1) := by
  obtain ⟨u,l,e,k⟩ := source w g h
  obtain ⟨t,q⟩ := site
  have v := r t u _ l (e.trans q.symm)
  rw [← k]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.succ_le_succ v)) _

theorem weighted {K a n d : Nat} (f : GuardSummit.Family a n)
    (w : Common d) (l : 23≤n)
    (h : ∃ m, 2^(n+d)=120455405+3^((68+2*K)+1)*m) :
    3^(2*K)*(a+1)≤2^(n+2*K) := by
  obtain ⟨p,y,z,s,t,u,g⟩ := w
  let L := 52+2*K
  have v := Nat.pow_le_pow_right (by decide : 0<2) l
  have z0 : z≤2^n-1 := by omega
  have b : ∃ m, 2^d*(2^n-1+1)=120455405+3^(p+(L+1))*m := by
    obtain ⟨m,e⟩ := h
    obtain ⟨i,q⟩ := Nat.pow_dvd_pow 3 (show p+(L+1)≤68+2*K+1 by unfold L;omega)
    rw [q,Nat.mul_assoc] at e
    rw [Nat.sub_add_cancel (Nat.two_pow_pos _),Nat.mul_comm,← Nat.pow_add]
    exact ⟨_,e⟩
  obtain ⟨x,o,r,e⟩ := source g z0 b
  have peak : run (2^n-1) n=3^n-1 := by
    have t0 := RiseClock.climb (a:=2^n-1) (k:=n) (q:=1) (by omega)
    omega
  have m := f.2.2.2.2.2.2.2 x o ⟨L+d+n,by rw [shifted,r,peak]⟩
  rw [Nat.sub_add_cancel (Nat.two_pow_pos _),← Nat.pow_add 2 (d+L)] at e
  have a0 : 3^(p+L)*(a+1)≤2^(d+L+n) := Nat.le_trans
    (Nat.mul_le_mul_left _ (Nat.succ_le_succ m)) (by change 3^(p+L)*(x+1)≤_;omega)
  have j : 2^(d+52)≤3^(p+52) := Nat.le_trans
    (Nat.pow_le_pow_right (by decide : 0<2) (by omega : d+52≤78))
    (Nat.le_trans (by decide : 2^78≤3^52) (Nat.pow_le_pow_right (by decide) (by omega)))
  rw [show d+L+n=d+52+(n+2*K) by unfold L;omega,Nat.pow_add 2 (d+52),
    show p+L=p+52+2*K by unfold L;omega,Nat.pow_add 3,Nat.mul_assoc] at a0
  exact Nat.le_of_mul_le_mul_left (Nat.le_trans a0 (Nat.mul_le_mul_right _ j)) (Nat.pow_pos (by decide))

#print axioms source
#print axioms guard
#print axioms words
#print axioms weighted
end SummitSharedWord
