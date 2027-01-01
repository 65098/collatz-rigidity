import TriplePath
namespace FreeTriples
open TriplePath
variable {α : Type} (f : Nat → α)
    (even : ∀ n, f (2*n) = f n)
    (odd : ∀ n, f (2*n+1) = f (3*n+2))

include even in
theorem double (p q : Nat) (e : q=2*p) : f p=f q := by
  rw [e,even]

include odd in
theorem next (p q : Nat) (e : 2*q=3*p+1) : f p=f q := by
  have h := odd (p/2)
  rw [show 2*(p/2)+1=p by omega,show 3*(p/2)+2=q by omega] at h
  exact h

include even odd
#print axioms double
#print axioms next

theorem free576_463 : claim f 576 463 := by
  intro t
  calc
    f (576*t+463) = f (864*t+695) := next f odd _ _ (by omega)
    _ = f (1296*t+1043) := next f odd _ _ (by omega)
    _ = f (1944*t+1565) := next f odd _ _ (by omega)
    _ = f (2916*t+2348) := next f odd _ _ (by omega)
    _ = f (1458*t+1174) := Eq.symm <| double f even _ _ (by omega)
    _ = f (729*t+587) := Eq.symm <| double f even _ _ (by omega)
    _ = f (486*t+391) := Eq.symm <| next f odd _ _ (by omega)
    _ = f (972*t+782) := double f even _ _ (by omega)
    _ = f (648*t+521) := Eq.symm <| next f odd _ _ (by omega)
    _ = f (1296*t+1042) := double f even _ _ (by omega)
    _ = f (2592*t+2084) := double f even _ _ (by omega)
    _ = f (3*(576*t+463)) := Eq.symm <| next f odd _ _ (by omega)
#print axioms free576_463
theorem free1152_443 : claim f 1152 443 := by
  intro t
  calc
    f (1152*t+443) = f (1728*t+665) := next f odd _ _ (by omega)
    _ = f (2592*t+998) := next f odd _ _ (by omega)
    _ = f (1296*t+499) := Eq.symm <| double f even _ _ (by omega)
    _ = f (1944*t+749) := next f odd _ _ (by omega)
    _ = f (2916*t+1124) := next f odd _ _ (by omega)
    _ = f (1458*t+562) := Eq.symm <| double f even _ _ (by omega)
    _ = f (729*t+281) := Eq.symm <| double f even _ _ (by omega)
    _ = f (486*t+187) := Eq.symm <| next f odd _ _ (by omega)
    _ = f (972*t+374) := double f even _ _ (by omega)
    _ = f (1944*t+748) := double f even _ _ (by omega)
    _ = f (3888*t+1496) := double f even _ _ (by omega)
    _ = f (2592*t+997) := Eq.symm <| next f odd _ _ (by omega)
    _ = f (5184*t+1994) := double f even _ _ (by omega)
    _ = f (3*(1152*t+443)) := Eq.symm <| next f odd _ _ (by omega)
#print axioms free1152_443
theorem free288_119 : claim f 288 119 := by
  intro t
  calc
    f (288*t+119) = f (432*t+179) := next f odd _ _ (by omega)
    _ = f (648*t+269) := next f odd _ _ (by omega)
    _ = f (972*t+404) := next f odd _ _ (by omega)
    _ = f (486*t+202) := Eq.symm <| double f even _ _ (by omega)
    _ = f (243*t+101) := Eq.symm <| double f even _ _ (by omega)
    _ = f (162*t+67) := Eq.symm <| next f odd _ _ (by omega)
    _ = f (324*t+134) := double f even _ _ (by omega)
    _ = f (648*t+268) := double f even _ _ (by omega)
    _ = f (1296*t+536) := double f even _ _ (by omega)
    _ = f (3*(288*t+119)) := Eq.symm <| next f odd _ _ (by omega)
#print axioms free288_119
end FreeTriples
